#!/usr/bin/perl
# Every `--diagnostics json` line validates against contracts/diagnostics.schema.json, and the
# rules the schema cannot say hold:
#   diag-schema.pl SCHEMA LINES
# SCHEMA is the JSON Schema file; LINES holds one JSON object per line. The validator supports the
# keywords the schema uses and fails on any other, so the subset cannot grow unnoticed. Rules
# beyond the schema: a message is not empty and has no trailing period; an error carries a fix
# with a one-line description; a fix without edits is a `placeholder`; `exact` fixes belong to
# E0017 E0023 E0024 E0026 E0027 E0210 E0216 E0907 E1411 E1508 only; `primary` is absent exactly for E1001 E1301
# E1302 E1303. First the validator itself runs on lines it must reject and lines it must accept.
# Prints `diag-schema: N lines checked`; exits 1 on any failure, 2 on bad input.
use strict;
use warnings;
use B ();
use JSON::PP ();

my ($schema_file, $lines_file) = @ARGV;
die "usage: diag-schema.pl SCHEMA LINES\n" unless defined $lines_file && @ARGV == 2;

sub slurp {
    open my $f, '<:raw', $_[0] or die "$_[0]: $!\n";
    local $/;
    my $d = <$f>;
    close $f;
    return defined $d ? $d : '';
}

my $json = JSON::PP->new->utf8->allow_nonref;
my $schema = $json->decode(slurp($schema_file));

# The instance as {t => type, v => value}: a JSON string and a JSON number are told apart by how
# the decoder made the scalar, before anything reads it as text.
sub tag {
    my ($v) = @_;
    return { t => 'object', v => { map { $_ => tag($v->{$_}) } keys %$v } } if ref $v eq 'HASH';
    return { t => 'array', v => [ map { tag($_) } @$v ] } if ref $v eq 'ARRAY';
    return { t => 'null' } unless defined $v;
    return { t => 'boolean', v => ($v ? 1 : 0) } if JSON::PP::is_bool($v);
    my $f = B::svref_2object(\$v)->FLAGS;
    my $num = ($f & (B::SVp_IOK() | B::SVp_NOK())) && !($f & B::SVp_POK());
    return { t => 'number', v => $v, int => (($f & B::SVp_IOK()) && !($f & B::SVp_NOK())) ? 1 : 0 } if $num;
    return { t => 'string', v => $v };
}

sub resolve {
    my ($ref) = @_;
    $ref =~ s{^#/}{} or return (undef, "unsupported \$ref $ref");
    my $n = $schema;
    for my $part (split m{/}, $ref) {
        return (undef, "dangling \$ref $ref") unless ref $n eq 'HASH' && exists $n->{$part};
        $n = $n->{$part};
    }
    return ($n, undef);
}

sub type_ok {
    my ($t, $v) = @_;
    return $v->{t} eq 'number' && $v->{int} if $t eq 'integer';
    return $v->{t} eq $t if grep { $_ eq $t } qw(object array string number boolean null);
    return 0;
}

sub same_const {
    my ($v, $c) = @_;
    return $v->{t} eq 'string' && $v->{v} eq $c if !ref $c && defined $c;
    return 0;
}

sub validate {
    my ($s, $v, $at, $errs) = @_;
    unless (ref $s eq 'HASH') {
        push @$errs, "$at: schema is not an object";
        return;
    }
    for my $k (sort keys %$s) {
        my $a = $s->{$k};
        if ($k =~ /^(?:\$schema|\$id|title|description|\$defs|then|else)$/) {
            next;
        } elsif ($k eq '$ref') {
            my ($t, $e) = resolve($a);
            if (defined $e) { push @$errs, $e } else { validate($t, $v, $at, $errs) }
        } elsif ($k eq 'oneOf') {
            my $n = grep { check($_, $v) } @$a;
            push @$errs, "$at: $n oneOf alternatives match, want 1" if $n != 1;
        } elsif ($k eq 'allOf') {
            validate($_, $v, $at, $errs) for @$a;
        } elsif ($k eq 'if') {
            my $branch = check($a, $v) ? $s->{then} : $s->{else};
            validate($branch, $v, $at, $errs) if defined $branch;
        } elsif ($k eq 'type') {
            my @ts = ref $a eq 'ARRAY' ? @$a : ($a);
            push @$errs, "$at: not of type @ts" unless grep { type_ok($_, $v) } @ts;
        } elsif ($k eq 'const') {
            push @$errs, "$at: not the const $a" unless same_const($v, $a);
        } elsif ($k eq 'enum') {
            push @$errs, "$at: not in the enum" unless grep { same_const($v, $_) } @$a;
        } elsif ($k eq 'pattern') {
            if ($a ne '^E[0-9]{4}$') {
                push @$errs, "$at: unsupported pattern $a";
            } elsif ($v->{t} eq 'string' && $v->{v} !~ /^E[0-9]{4}\z/) {
                push @$errs, "$at: \"$v->{v}\" does not match $a";
            }
        } elsif ($k eq 'minimum') {
            push @$errs, "$at: below the minimum $a" if $v->{t} eq 'number' && $v->{v} < $a;
        } elsif ($k eq 'required') {
            if ($v->{t} eq 'object') {
                for my $r (@$a) { push @$errs, "$at: required key \"$r\" missing" unless exists $v->{v}{$r} }
            }
        } elsif ($k eq 'properties') {
            if ($v->{t} eq 'object') {
                for my $pk (sort keys %{ $v->{v} }) {
                    validate($a->{$pk}, $v->{v}{$pk}, "$at.$pk", $errs) if exists $a->{$pk};
                }
            }
        } elsif ($k eq 'additionalProperties') {
            if ($v->{t} eq 'object') {
                my $props = $s->{properties} || {};
                for my $pk (sort keys %{ $v->{v} }) {
                    next if exists $props->{$pk};
                    if (JSON::PP::is_bool($a)) {
                        push @$errs, "$at: unexpected key \"$pk\"" unless $a;
                    } else {
                        validate($a, $v->{v}{$pk}, "$at.$pk", $errs);
                    }
                }
            }
        } elsif ($k eq 'items') {
            if ($v->{t} eq 'array') {
                my $i = 0;
                validate($a, $_, "$at\[" . $i++ . "]", $errs) for @{ $v->{v} };
            }
        } else {
            push @$errs, "$at: unsupported schema keyword \"$k\"";
        }
    }
}

sub check {
    my ($s, $v) = @_;
    my @errs;
    validate($s, $v, '$', \@errs);
    return !@errs;
}

# the parsed object of LINE, or (undef, why)
sub parse_line {
    my ($line) = @_;
    my $d = eval { $json->decode($line) };
    return (undef, "not JSON: $@") unless defined $d || !$@;
    return (tag($d), undef);
}

# the problems of one line: schema errors, then the rules beyond the schema
sub problems {
    my ($line) = @_;
    my ($v, $e) = parse_line($line);
    return ($e) if defined $e;
    my @errs;
    validate($schema, $v, '$', \@errs);
    return @errs if @errs;
    return () unless $v->{t} eq 'object' && $v->{v}{kind}{v} eq 'diagnostic';
    my $o = $v->{v};
    my $code = $o->{code}{v};
    my $msg = $o->{message}{v};
    push @errs, 'empty message' if $msg eq '';
    push @errs, 'message spans lines' if $msg =~ /\n/;
    push @errs, 'message ends with a period' if $msg =~ /\.\z/;
    my %noloc = map { $_ => 1 } qw(E1001 E1301 E1302 E1303);
    push @errs, 'primary missing for a located code' if !$noloc{$code} && !exists $o->{primary};
    push @errs, 'primary given for a location-less code' if $noloc{$code} && exists $o->{primary};
    if ($o->{severity}{v} eq 'error') {
        my $d = exists $o->{fix} ? $o->{fix}{v}{description}{v} : '';
        push @errs, 'error without a fix description' if !defined $d || $d eq '';
    }
    if (exists $o->{fix}) {
        my $fix = $o->{fix}{v};
        my $appl = $fix->{applicability}{v};
        my $edits = exists $fix->{edits} ? scalar @{ $fix->{edits}{v} } : 0;
        push @errs, 'fix description spans lines' if $fix->{description}{v} =~ /\n/;
        push @errs, 'a fix without edits is not a placeholder' if $edits == 0 && $appl ne 'placeholder';
        my %exact = map { $_ => 1 } qw(E0017 E0023 E0024 E0026 E0027 E0210 E0216 E0907 E1411 E1508);
        push @errs, "an exact fix on $code" if $appl eq 'exact' && !$exact{$code};
    }
    return @errs;
}

my $fail = 0;
my @bad = (
    '{"kind":"diagnostic","code":"E0101","severity":"error","message":"m","case":""}',
    '{"kind":"diagnostic","code":"E0101","severity":"error","message":"m","case":"","fix":{"description":"d","edits":[]}}',
    '{"kind":"diagnostic","code":"E0101","severity":"error","message":"m","case":"","fix":{"description":"d","applicability":"sure","edits":[]}}',
    '{"kind":"diagnostic","code":"X0101","severity":"warning","message":"m","case":""}',
    '{"kind":"diagnostic","code":"E0101","severity":"warning","message":"m","case":"","extra":1}',
    '{"kind":"diagnostic","code":"E0101","severity":"warning","message":"m"}',
    '{"kind":"diagnostic","code":"E1205","severity":"warning","message":"m","case":"","primary":{"file":"a","line":1,"col":0,"len":0,"offset":0}}',
    '{"kind":"diagnostic","code":"E1205","severity":"warning","message":"m","case":"","primary":{"file":"a","line":1,"col":1,"len":0}}',
    '{"kind":"diagnostic","code":"E1205","severity":"warning","message":"m","case":"","primary":{"file":"a","line":"1","col":1,"len":0,"offset":0}}',
    '{"kind":"diagnostic","code":"E1508","severity":"suggestion","message":"m","case":"","fn":"main.f","fix":{"description":"d","applicability":"exact","edits":[]}}',
    '{"kind":"diagnostic","code":"E1508","severity":"suggestion","message":"m","case":"","fix":{"description":"d","applicability":"exact","preserves":"all","edits":[]}}',
    '{"kind":"diagnostic","code":"E1508","severity":"suggestion","message":"m","case":"","fn":"main.f","fix":{"description":"d","applicability":"exact","preserves":"most","edits":[]}}',
);
my @good = (
    '{"kind":"diagnostic","code":"E1205","severity":"warning","message":"m","case":""}',
    '{"kind":"diagnostic","code":"E1205","severity":"warning","message":"m","case":"","primary":{"file":"a","line":1,"col":1,"len":0,"offset":0}}',
    '{"kind":"diagnostic","code":"E0101","severity":"error","message":"m","case":"","primary":{"file":"a","line":1,"col":1,"len":0,"offset":0},"fix":{"description":"d","applicability":"placeholder","edits":[]}}',
    '{"kind":"timings","stages":[{"stage":"lex","ms":1.5,"items":10}]}',
    '{"kind":"diagnostic","code":"E1508","severity":"suggestion","message":"m","case":"","fn":"main.f","target":"x86_64-linux","fix":{"description":"d","applicability":"exact","preserves":"all","edits":[]},"payoff":{"metric":"effects","scope":"fn","before":2,"after":0}}',
);
for my $l (@bad) {
    my ($v, $e) = parse_line($l);
    my @errs;
    validate($schema, $v, '$', \@errs) if defined $v;
    if (!@errs) { print "diag-schema: validator accepts a bad line: $l\n"; $fail = 1 }
}
for my $l (@good) {
    my ($v) = parse_line($l);
    my @errs;
    validate($schema, $v, '$', \@errs) if defined $v;
    if (@errs) { print "diag-schema: validator rejects a good line: $l: @errs\n"; $fail = 1 }
}

open my $in, '<:raw', $lines_file or die "$lines_file: $!\n";
my $n = 0;
while (my $line = <$in>) {
    chomp $line;
    $n++;
    my @errs = problems($line);
    if (@errs) {
        print "diag-schema: line $n: ", join('; ', @errs), ": $line\n";
        $fail = 1;
    }
}
close $in;
print "diag-schema: $n lines checked\n";
exit($fail ? 1 : 0);
