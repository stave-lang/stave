param(
    [Parameter(Mandatory = $true)][string]$Programs,
    [string]$Results = '',
    [string]$Expected = '',
    [string]$Arch = '',
    [string]$Only = '',
    [int]$Jobs = 1,
    [int]$Limit = 60
)
Set-StrictMode -Version 2
$ErrorActionPreference = 'Stop'
$utf8 = New-Object System.Text.UTF8Encoding($false)
[Diagnostics.Process]::GetCurrentProcess().PriorityClass = 'High'

function Read-Text($path) { return [IO.File]::ReadAllText($path, $utf8) }

function Read-Lines($path) {
    return @((Read-Text $path).Split("`n") | ForEach-Object { $_.TrimEnd("`r") } | Where-Object { $_ -ne '' })
}

function New-Case($exe, $label, $base) {
    return @{ Exe = $exe; Label = $label; Base = $base; Args = ''; Code = 0; Silent = $false; Unread = $false; Texts = @() }
}

function Get-Cases($folder, $exe) {
    $file = [IO.Path]::GetFileNameWithoutExtension($exe)
    $base = Join-Path (Split-Path $exe) ([IO.Path]::GetFileNameWithoutExtension($file))
    if (Test-Path -LiteralPath "$base.cases") {
        foreach ($line in (Read-Lines "$base.cases")) {
            $part = $line.Split("`t")
            $case = New-Case $exe "$folder/$file $($part[0])" $base
            $case.Args = $part[0]
            $case.Code = [int]$part[1]
            if ($part[2] -eq '-') { $case.Silent = $true } else { $case.Texts = @($part[2]) }
            $case
        }
        return
    }
    $case = New-Case $exe "$folder/$file" $base
    if (Test-Path -LiteralPath "$base.args") { $case.Args = (Read-Text "$base.args").TrimEnd("`r", "`n") }
    if (Test-Path -LiteralPath "$base.code") { $case.Code = [int](Read-Text "$base.code").Trim() }
    if (Test-Path -LiteralPath "$base.err") { $case.Texts = @(Read-Lines "$base.err") }
    foreach ($whole in @(Get-ChildItem -Path "$base.has*" | Sort-Object Name)) { $case.Texts += (Read-Text $whole.FullName) }
    $case
}

function Start-Case($case, $number) {
    $room = Join-Path $top ('{0} {1} x' -f $number, [char]0xE9)
    $work = Join-Path $room 'work'
    $temp = Join-Path $room 'temp'
    $null = New-Item -ItemType Directory -Force -Path $work, $temp
    if (Test-Path -LiteralPath "$($case.Base).files") {
        Copy-Item -Path (Join-Path "$($case.Base).files" '*') -Destination $work -Recurse
    }
    $info = New-Object System.Diagnostics.ProcessStartInfo
    $info.FileName = $case.Exe
    $info.Arguments = $case.Args
    $info.WorkingDirectory = $work
    $info.UseShellExecute = $false
    $info.RedirectStandardInput = $true
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    $info.EnvironmentVariables['TEMP'] = $temp
    $info.EnvironmentVariables['TMP'] = $temp
    if (Test-Path -LiteralPath "$($case.Base).vars") {
        foreach ($line in (Read-Lines "$($case.Base).vars")) {
            $at = $line.IndexOf('=')
            $info.EnvironmentVariables[$line.Substring(0, $at)] = $line.Substring($at + 1)
        }
    }
    $case.Room = $room
    $case.Temp = $temp
    $case.Late = $false
    $case.Out = New-Object IO.MemoryStream
    $case.Err = New-Object IO.MemoryStream
    $case.Clock = [Diagnostics.Stopwatch]::StartNew()
    $case.Process = [Diagnostics.Process]::Start($info)
    $null = $case.Process.Handle
    $case.OutTask = $case.Process.StandardOutput.BaseStream.CopyToAsync($case.Out)
    $case.ErrTask = $case.Process.StandardError.BaseStream.CopyToAsync($case.Err)
    $stdin = $case.Process.StandardInput.BaseStream
    try {
        if (Test-Path -LiteralPath "$($case.Base).in") {
            $bytes = [IO.File]::ReadAllBytes("$($case.Base).in")
            $stdin.Write($bytes, 0, $bytes.Length)
        }
        $stdin.Dispose()
    } catch [IO.IOException] {
        $case.Unread = $true
    }
}

function Test-Ended($case) {
    if ($case.Process.HasExited -and $case.OutTask.IsCompleted -and $case.ErrTask.IsCompleted) { return $true }
    if ($case.Clock.Elapsed.TotalSeconds -lt $Limit) { return $false }
    if (-not $case.Late) {
        $case.Late = $true
        $case.Hung = -not $case.Process.HasExited
        $null = & cmd.exe /d /c "taskkill /T /F /PID $($case.Process.Id) 2>&1"
        return $false
    }
    return $case.Clock.Elapsed.TotalSeconds -gt $Limit + 10
}

function Test-Case($case) {
    $why = @()
    if ($case.Late) {
        if ($case.Hung) { return @("still running after $Limit seconds") }
        return @("ended, but something still holds its output after $Limit seconds")
    }
    $seconds = [int]($case.Process.ExitTime - $case.Process.StartTime).TotalSeconds
    if ($seconds -gt $Limit) { return @("ended, but only after $seconds seconds") }
    $code = $case.Process.ExitCode
    if ($code -ne $case.Code) { $why += "status $code, not $($case.Code)" }
    if ($case.Unread) { $why += 'it did not take its input' }
    if (Test-Path -LiteralPath "$($case.Base).out") {
        $want = [IO.File]::ReadAllBytes("$($case.Base).out")
        if (-not [Linq.Enumerable]::SequenceEqual([byte[]]$want, [byte[]]$case.Out.ToArray())) { $why += 'stdout differs' }
    }
    $err = $utf8.GetString($case.Err.ToArray())
    if ($case.Silent -and $err -ne '') { $why += 'stderr is not empty' }
    foreach ($text in $case.Texts) {
        if (-not $err.Contains($text)) { $why += "no '$($text.Replace("`r", '').Replace("`n", '\n'))' in stderr" }
    }
    $left = @(Get-ChildItem -LiteralPath $case.Temp -Force)
    if ($left.Count -gt 0) { $why += "$($left.Count) files left in TEMP" }
    return $why
}

function Write-Bytes($name, $stream) {
    $bytes = $stream.ToArray()
    if ($bytes.Length -eq 0) { return }
    $n = [Math]::Min($bytes.Length, 600)
    Write-Host "  $name ($($bytes.Length) bytes): $($utf8.GetString($bytes, 0, $n).TrimEnd().Replace("`n", "`n    "))"
}

if ($Programs -eq '' -or -not (Test-Path -LiteralPath $Programs)) { throw "no folder $Programs" }
$Programs = (Resolve-Path -LiteralPath $Programs).ProviderPath
$paths = $ExecutionContext.SessionState.Path
if ($Results -ne '') { $Results = $paths.GetUnresolvedProviderPathFromPSPath($Results) }
if ($Expected -ne '') { $Expected = $paths.GetUnresolvedProviderPathFromPSPath($Expected) }
$known = @{}
if ($Expected -ne '') {
    foreach ($line in (Read-Lines $Expected)) {
        $part = $line.Split("`t")
        if ($part.Count -ne 4 -or $part[2] -notmatch '^-?[0-9]+$' -or $part[3].Trim().Length -lt 10) { throw "$Expected wants NAME, ARCH or any, the status, and a reason, with tabs between them: $line" }
        if ($part[1] -eq 'any' -or $part[1] -eq $Arch) { $known[$part[0]] = @{ Code = $part[2]; Reason = $part[3].Trim() } }
    }
}

$cases = @()
$rows = New-Object 'System.Collections.Generic.List[string]'
$count = @{ passed = 0; failed = 0; expected = 0; 'not run' = 0 }
$seen = @{}
$folders = @{}

function Add-Row($label, $state, $ms, $reason) {
    $count[$state] += 1
    $rows.Add("$label`t$state`t$ms`t$($reason.Replace("`t", ' ').Replace("`r", ''))")
}

function Add-Result($label, $ms, $why, $code) {
    $seen[$label] = $true
    $reason = $why -join '; '
    if ($known.ContainsKey($label)) {
        $listed = $known[$label]
        if ($why.Count -gt 0 -and "$code" -eq $listed.Code) {
            Add-Row $label 'expected' $ms "$($listed.Reason) ($reason)"
            return $true
        }
        if ($why.Count -gt 0) {
            $reason = "$reason; listed as an expected failure with status $($listed.Code)"
        } else {
            $reason = 'passes, but is listed as an expected failure: take the line out'
        }
    } elseif ($why.Count -eq 0) {
        Add-Row $label 'passed' $ms ''
        return $true
    }
    Add-Row $label 'failed' $ms $reason
    Write-Host "FAILED ${label}: $reason"
    return $false
}

foreach ($dir in @(Get-ChildItem -LiteralPath $Programs | Where-Object { $_.PSIsContainer } | Sort-Object Name)) {
    $folders[$dir.Name] = $true
    $list = Join-Path $dir.FullName 'left_out.tsv'
    if (Test-Path -LiteralPath $list) {
        foreach ($line in (Read-Lines $list)) {
            $part = $line.Split("`t")
            $label = "$($dir.Name)/$($part[0])"
            if ($Only -ne '' -and $label -notmatch $Only) { continue }
            if ($part[1] -eq 'build') { $null = Add-Result $label 0 @("does not build: $($part[2])") 'none' } else { Add-Row $label 'not run' 0 $part[2] }
        }
    }
    foreach ($exe in @(Get-ChildItem -LiteralPath $dir.FullName -Filter '*.exe' | Sort-Object Name)) {
        $cases += @(Get-Cases $dir.Name $exe.FullName | Where-Object { $Only -eq '' -or $_.Label -match $Only })
    }
}

$top = Join-Path ([IO.Path]::GetTempPath()) "stave-win-$PID"
$null = New-Item -ItemType Directory -Force -Path $top
$running = New-Object 'System.Collections.Generic.List[object]'
$next = 0
while ($next -lt $cases.Count -or $running.Count -gt 0) {
    while ($next -lt $cases.Count -and $running.Count -lt $Jobs) {
        $case = $cases[$next]
        $next += 1
        try {
            Start-Case $case $next
            $running.Add($case)
        } catch {
            $null = Add-Result $case.Label 0 @("does not start: $($_.Exception.Message)") 'none'
        }
    }
    $ended = @($running | Where-Object { Test-Ended $_ })
    if ($ended.Count -eq 0) { Start-Sleep -Milliseconds 5 }
    foreach ($case in $ended) {
        $null = $running.Remove($case)
        $ms = [int]$case.Clock.Elapsed.TotalMilliseconds
        $why = @(Test-Case $case)
        $code = if ($case.Late) { 'none' } else { $case.Process.ExitCode }
        if (-not (Add-Result $case.Label $ms $why $code)) {
            Write-Bytes 'stdout' $case.Out
            Write-Bytes 'stderr' $case.Err
        }
        $null = & cmd.exe /d /c "rd /s /q `"\\?\$($case.Room)`" 2>&1"
    }
}
$null = & cmd.exe /d /c "rd /s /q `"\\?\$top`" 2>&1"

if ($Only -eq '') {
    foreach ($label in $known.Keys) {
        if ($folders.ContainsKey($label.Split('/')[0]) -and -not $seen.ContainsKey($label)) {
            Add-Row $label 'failed' 0 'listed as an expected failure, but there is no such program'
            Write-Host "FAILED ${label}: listed as an expected failure, but there is no such program"
        }
    }
}
if ($Results -ne '') {
    $null = New-Item -ItemType Directory -Force -Path (Split-Path -Parent $Results)
    [IO.File]::WriteAllText($Results, "program`tresult`tms`treason`n" + (($rows | Sort-Object) -join "`n") + "`n", $utf8)
}
Write-Host "passed $($count.passed), failed $($count.failed), expected failures $($count.expected), not run $($count['not run'])"
if ($count.failed -gt 0 -or $count.passed -eq 0) { exit 1 }
exit 0
