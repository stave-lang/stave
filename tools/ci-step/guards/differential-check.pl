#!/usr/bin/perl
# Output checks of tools/ci-step/stage1-differential.sh.
#
#   differential-check.pl lines OUT N [REF]
#       OUT has N lines `<vector tokens> = <reference tokens>`; on every line the two token lists
#       are equal; with REF, every line also equals the line of REF (same tokens).
#   differential-check.pl trace ERR ARM FN...
#       Every line of ERR is `dispatch: <fn> -> <arm fn>`: the arm of each FN (`main:<f>`, a
#       dispatch fn of the program, or `std:<f>`, a dispatch fn of std.slice named `<g>_cpu`) is
#       the one ARM (v4, v3, base) selects, and every FN has a line. A `dispatch:` line of
#       another fn is not checked.
#
#   differential-check.pl oracle KERNEL CASES OUT [RULES]
#       OUT is the output of kernel program KERNEL on CASES (cases.bin); for the kernels below,
#       the reference tokens (right of ` =`) of every line are computed here, from the raw
#       arrays, and must equal them: `utf8*` (validity as Unicode defines it, the number of
#       bytes that are not continuation bytes), `bytesearch*` (first and last index of the key
#       byte, or the length; count), `sum_disp` (wrapping sums), `reduce*` (the two-level rule of
#       LANG.md: 32 / 16 lanes from -0.0 in blocks of 4096, block sums by the tree; the four
#       results of a line all equal it). With RULES (a `reduce` kernel), the cases must also
#       tell that rule from each variant: half or twice the lanes, sequential, lanes from +0.0,
#       one level, half or twice the block, block sums left to right, and NaN-ness under other
#       lane counts.
#   differential-check.pl contains SRC ERR
#       ERR holds the text of every `//~ STDERR-CONTAINS "<text>"` line of SRC (escapes `\\ \" \n \t`).
#
# Tokens: `u<n>` / `i<n>` integers, `f<bits>` an f32, `d<bits>` an f64 (decimal bit patterns),
# `h<n>` an array hash. Two NaNs of one float type are equal whatever their sign and payload
# (unspecified, LANG.md); every other token, `-0.0` included, compares exactly.
# Prints one `FAIL ...` line per problem (the first few of each kind) and exits 1 if there is one.
use strict;
use warnings;
no warnings "portable";

my $mode = shift @ARGV // '';
my $bad = 0;

sub fail {
    my ($msg) = @_;
    print "FAIL $msg\n";
    $bad = 1;
}

sub is_nan {
    my ($t) = @_;
    if ($t =~ /^f(\d+)$/) {
        my $b = $1 + 0;
        return (($b & 0x7f800000) == 0x7f800000) && (($b & 0x007fffff) != 0);
    }
    if ($t =~ /^d(\d+)$/) {
        my $b = $1 + 0;
        return (($b & 0x7ff0000000000000) == 0x7ff0000000000000) && (($b & 0x000fffffffffffff) != 0);
    }
    return 0;
}

sub same {
    my ($a, $b) = @_;
    return 1 if $a eq $b;
    return substr($a, 0, 1) eq substr($b, 0, 1) && is_nan($a) && is_nan($b);
}

sub same_tokens {
    my ($x, $y) = @_;
    my @a = split ' ', $x;
    my @b = split ' ', $y;
    return 0 if @a != @b;
    for my $i (0 .. $#a) {
        return 0 unless same($a[$i], $b[$i]);
    }
    return 1;
}

sub read_lines {
    my ($path) = @_;
    open(my $fh, '<', $path) or do { fail("cannot read $path"); return (); };
    my @l = <$fh>;
    close $fh;
    chomp @l;
    return @l;
}

# --- the oracle: the reference results, computed from the raw cases -------------------------------

my $NEG_ZERO = unpack('d<', pack('Q<', 1 << 63));
my $BLOCK = 4096;
my ($L32, $L64) = (32, 16);

# Perl adds and multiplies two integral values as integers, which loses the sign of a zero.
sub negative { return (unpack('Q<', pack('d<', $_[0])) >> 63) ? 1 : 0; }

sub fadd {
    my ($x, $y) = @_;
    my $r = $x + $y;
    return $r if $r != 0;
    return ($x == 0 && $y == 0 && negative($x) && negative($y)) ? $NEG_ZERO : 0.0;
}

sub fmul {
    my ($x, $y) = @_;
    my $r = $x * $y;
    return $r if $r != 0;
    return (negative($x) != negative($y)) ? $NEG_ZERO : 0.0 if $x == 0 || $y == 0;
    return $r;
}

# The nearest f32 (perl's pack turns every finite double above the f32 maximum into infinity, but
# those below the maximum plus half an ulp round down to it) and the nearest f64 (an integral
# result of fadd or fmul is still an exact integer).
my $F32_MAX = unpack('f<', pack('V', 0x7f7fffff));
my $F32_OVER = $F32_MAX + 2**103;

sub r32 {
    my $a = abs($_[0]);
    return $_[0] < 0 ? -$F32_MAX : $F32_MAX if $a > $F32_MAX && $a < $F32_OVER;
    return unpack('f<', pack('f<', $_[0]));
}

sub r64 { return unpack('d<', pack('d<', $_[0])); }
sub add32 { return r32(fadd($_[0], $_[1])); }
sub add64 { return r64(fadd($_[0], $_[1])); }
sub mul32 { return r32(fmul($_[0], $_[1])); }
sub mul64 { return r64(fmul($_[0], $_[1])); }

sub tok32 { return 'f' . unpack('V', pack('f<', $_[0])); }
sub tok64 { return 'd' . unpack('Q<', pack('d<', $_[0])); }

# Lane l starts at `start` and adds terms l, l + L, .. in order, then lane j adds lane j + w
# for w = L/2, .., 1.
sub lanes {
    my ($t, $l, $start, $add) = @_;
    my @lane = ($start) x $l;
    my $i = 0;
    for my $x (@$t) {
        $lane[$i] = $add->($lane[$i], $x);
        $i = 0 if ++$i == $l;
    }
    for (my $w = $l >> 1; $w > 0; $w >>= 1) {
        for my $j (0 .. $w - 1) { $lane[$j] = $add->($lane[$j], $lane[$j + $w]); }
    }
    return $lane[0];
}

# Neighbours 2i + 1 are added into 2i and a last odd one is carried, until one sum is left.
sub tree {
    my ($v, $add) = @_;
    while (@$v > 1) {
        my @w;
        for (my $j = 0; $j + 1 < @$v; $j += 2) { push @w, $add->($v->[$j], $v->[$j + 1]); }
        push @w, $v->[-1] if @$v % 2;
        $v = \@w;
    }
    return $v->[0];
}

# A variant of the rule: lanes of f32 and f64, the lane start, the block, block sums by the
# tree or (tree 0) left to right.
sub std_rule { return { l32 => $L32, l64 => $L64, start => $NEG_ZERO, block => $BLOCK, tree => 1 }; }

sub rule_sum {
    my ($t, $r, $is32) = @_;
    my $add = $is32 ? \&add32 : \&add64;
    my $l = $is32 ? $r->{l32} : $r->{l64};
    my $start = $r->{start};
    return lanes($t, $l, $start, $add) if @$t == 0;
    my $b = $r->{block} < @$t ? $r->{block} : @$t;
    my @sums;
    for (my $i = 0; $i < @$t; $i += $b) {
        my $e = $i + $b - 1;
        $e = $#$t if $e > $#$t;
        push @sums, lanes([@$t[$i .. $e]], $l, $start, $add);
    }
    if ($r->{tree}) { return tree(\@sums, $add); }
    my $acc = shift @sums;
    $acc = $add->($acc, $_) for @sums;
    return $acc;
}

sub reduce_token {
    my ($c, $r) = @_;
    my $kind = $c->{kind};
    my @a = unpack($kind % 2 ? 'd<*' : 'f<*', $c->{arrays}[0]);
    if ($kind >= 2) {
        my @b = unpack($kind % 2 ? 'd<*' : 'f<*', $c->{arrays}[1]);
        @a = map { ($kind % 2 ? \&mul64 : \&mul32)->($a[$_], $b[$_]) } 0 .. $#a;
    }
    return $kind % 2 ? tok64(rule_sum(\@a, $r, 0)) : tok32(rule_sum(\@a, $r, 1));
}

sub read_cases {
    my ($path, $kernel) = @_;
    open(my $fh, '<:raw', $path) or do { fail("cannot read $path"); return (); };
    local $/;
    my $d = <$fh>;
    close $fh;
    my $n = unpack('V', substr($d, 0, 4));
    my $p = 4;
    my @cases;
    for (1 .. $n) {
        my ($kind, $len, $mis, $param) = unpack('V4', substr($d, $p, 16));
        $p += 16;
        my @w = (1);
        if ($kernel =~ /^reduce/) {
            @w = ($kind == 0 ? (4) : $kind == 1 ? (8) : $kind == 2 ? (4, 4) : (8, 8));
        } elsif ($kernel =~ /^sum_disp/ && $kind == 0) {
            @w = (4);
        }
        my @arrays;
        for my $w (@w) {
            push @arrays, substr($d, $p, $len * $w);
            $p += $len * $w;
        }
        push @cases, { kind => $kind, len => $len, param => $param, arrays => \@arrays };
    }
    fail("$path: " . ($p == length($d) ? '' : 'trailing bytes, ') . 'case count ' . scalar(@cases)) if $p != length($d);
    return @cases;
}

# Well-formed UTF-8 (Unicode Table 3-7).
my $UTF8 = qr/\A(?:[\x00-\x7f]|[\xc2-\xdf][\x80-\xbf]|\xe0[\xa0-\xbf][\x80-\xbf]|[\xe1-\xec\xee\xef][\x80-\xbf]{2}|\xed[\x80-\x9f][\x80-\xbf]|\xf0[\x90-\xbf][\x80-\xbf]{2}|[\xf1-\xf3][\x80-\xbf]{3}|\xf4[\x80-\x8f][\x80-\xbf]{2})*\z/;

sub expected {
    my ($kernel, $c) = @_;
    my $xs = $c->{arrays}[0];
    if ($kernel =~ /^utf8/) {
        my $points = () = $xs =~ /[^\x80-\xbf]/g;
        return 'u' . ($xs =~ $UTF8 ? 1 : 0) . " u$points";
    }
    if ($kernel =~ /^bytesearch/) {
        my $key = chr($c->{param} & 255);
        my $n = length($xs);
        my $first = index($xs, $key);
        my $last = rindex($xs, $key);
        my $count = () = $xs =~ /\Q$key\E/gs;
        return 'u' . ($first < 0 ? $n : $first) . ' u' . ($last < 0 ? $n : $last) . " u$count";
    }
    if ($kernel =~ /^sum_disp/) {
        if ($c->{kind} == 0) {
            my $s = 0;
            $s = ($s + $_) & 0xffffffff for unpack('V*', $xs);
            return 'i' . ($s >= 0x80000000 ? $s - 0x100000000 : $s);
        }
        my $s = 0;
        $s = ($s + $_) & 0xffffffff for unpack('C*', $xs);
        return "u$s";
    }
    if ($kernel =~ /^reduce/) {
        my $t = reduce_token($c, std_rule());
        return "$t $t $t $t";
    }
    return undef;
}

sub rules_tell_apart {
    my ($cases) = @_;
    my $s = std_rule();
    my %v = (
        'L/2' => { %$s, l32 => $L32 / 2, l64 => $L64 / 2 },
        '2L' => { %$s, l32 => 2 * $L32, l64 => 2 * $L64 },
        'sequential' => { %$s, l32 => 1, l64 => 1, block => 1 << 40 },
        '+0.0' => { %$s, start => 0.0 },
        'one level' => { %$s, block => 1 << 40 },
        'B/2' => { %$s, block => $BLOCK / 2 },
        '2B' => { %$s, block => 2 * $BLOCK },
        'left fold' => { %$s, tree => 0 },
    );
    my @names = ('L/2', '2L', 'sequential', '+0.0', 'one level', 'B/2', '2B', 'left fold');
    for my $kind (0 .. 3) {
        my %n = map { $_ => 0 } @names, 'NaN-ness';
        for my $c (grep { $_->{kind} == $kind } @$cases) {
            my $want = reduce_token($c, $s);
            my %got = map { $_ => reduce_token($c, $v{$_}) } @names;
            $n{$_}++ for grep { !same($want, $got{$_}) } @names;
            my $nan = is_nan($want) ? 1 : 0;
            $n{'NaN-ness'}++ if $nan != (is_nan($got{'L/2'}) ? 1 : 0) || $nan != (is_nan($got{'2L'}) ? 1 : 0);
        }
        for my $name (@names, 'NaN-ness') {
            fail("reduce kind $kind: no case tells the std rule from the variant `$name`") if $n{$name} == 0;
        }
    }
}

if ($mode eq 'lines') {
    my ($out, $n, $ref) = @ARGV;
    my @l = read_lines($out);
    my @r = defined $ref ? read_lines($ref) : ();
    fail("$out: " . scalar(@l) . " lines for $n cases") if @l != $n;
    if (defined $ref && @r != @l) {
        fail("$out: " . scalar(@l) . " lines, the first leg's " . scalar(@r));
    }
    my ($self, $cross) = (0, 0);
    for my $i (0 .. $#l) {
        my $line = $l[$i];
        my ($v, $r) = split / =/, $line, 2;
        if (!defined $r || $v !~ /\S/ || !same_tokens($v, $r)) {
            fail("case $i: the vector tokens differ from the reference tokens: $line") if $self++ < 3;
        }
        if (defined $ref && $i <= $#r && !same_tokens($line, $r[$i])) {
            fail("case $i: differs from the first leg: $line | $r[$i]") if $cross++ < 3;
        }
    }
    fail("$self lines of $out differ from their references") if $self > 3;
    fail("$cross lines of $out differ from the first leg") if $cross > 3;
} elsif ($mode eq 'trace') {
    my ($err, $arm, @fns) = @ARGV;
    my @l = read_lines($err);
    my %want;
    for my $f (@fns) {
        $want{$f} = 0;
    }
    for my $line (@l) {
        if ($line !~ /^dispatch: (\S+) -> (\S+)$/) {
            fail("$err: stderr line `$line`");
            next;
        }
        my ($f, $a) = ($1, $2);
        my ($key, $ok);
        if ($f =~ /^main\.(.+)$/) {
            my $g = $1;
            $key = "main:$g";
            next unless exists $want{$key};
            $ok = $arm eq 'base' ? $a =~ /^base\./ : $a eq "main.${g}_$arm";
        } elsif ($f =~ /^std\.slice\.(.+)_cpu$/) {
            my $g = $1;
            $key = "std:${g}_cpu";
            next unless exists $want{$key};
            $ok = ($arm eq 'v4' || $arm eq 'v3') ? $a eq "std.slice.${g}_$arm" : $a eq "std.slice.$g";
        } else {
            next;
        }
        $want{$key} = 1;
        fail("trace line `$line`: want the $arm arm") unless $ok;
    }
    for my $f (sort keys %want) {
        fail("no trace line for $f (want the $arm arm)") unless $want{$f};
    }
} elsif ($mode eq 'oracle') {
    my ($kernel, $cases, $out, $rules) = @ARGV;
    exit 0 unless $kernel =~ /^(utf8|bytesearch|sum_disp|reduce)/;
    my @c = read_cases($cases, $kernel);
    my @l = read_lines($out);
    fail("$out: " . scalar(@l) . ' lines for ' . scalar(@c) . ' cases') if @l != @c;
    my $off = 0;
    for my $i (0 .. $#c) {
        last if $i > $#l;
        my $want = expected($kernel, $c[$i]);
        last unless defined $want;
        my (undef, $r) = split / =/, $l[$i], 2;
        if (!defined $r || !same_tokens($r, $want)) {
            fail("case $i: the reference tokens of $l[$i] are not ($want)") if $off++ < 3;
        }
    }
    fail("$off reference lines differ from the oracle") if $off > 3;
    rules_tell_apart(\@c) if $rules && $kernel eq 'reduce';
} elsif ($mode eq 'contains') {
    my ($src, $err) = @ARGV;
    my $text = join("\n", read_lines($err)) . "\n";
    my $n = 0;
    for my $line (read_lines($src)) {
        next unless $line =~ /^\/\/~ STDERR-CONTAINS "(.*)"\s*$/;
        my $want = $1;
        $want =~ s/\\(.)/$1 eq 'n' ? "\n" : $1 eq 't' ? "\t" : $1/ge;
        $n++;
        fail("stderr lacks `$want`: " . substr($text, 0, 200)) if index($text, $want) < 0;
    }
    fail("$src: no STDERR-CONTAINS line") if $n == 0;
} else {
    print "usage: differential-check.pl lines OUT N [REF] | trace ERR ARM FN... | oracle KERNEL CASES OUT [RULES] | contains SRC ERR\n";
    exit 2;
}
exit($bad ? 1 : 0);
