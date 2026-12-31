import os, sys, tempfile, types

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import own

SURE = '''theorem old_f.fills0 : A64Safe.Fill.Fills .x [.x] old_f.blocks 0 (.lit 28) [] :=
  A64Safe.Fill.fills (by kernel_rfl)

def old_f.sure0 : A64Run.Deal := { name := "old_f", args := [.x], spans := [{ at_ := 0, size := (.lit 28), wr := true }] }

theorem old_f.vouched0 (hk : old_f.linked img entry) : A64Safe.Fill.Vouched img [%s] entry old_f.sure0 := by

'''
PLAIN = 'def old_f.deal : A64Run.Deal := { name := "old_f", spans := [{ at_ := 0, size := (.lit 28), wr := true, fill := some (.lit 0) }] }\n\n'
OWN = '\ntheorem old_g.own (img : Mem) :\n    (∃ ans, Heard old_g.fn.u base s ans) ∧ A64Safe.Fill.Backed img [%s] callee old_g.fn.u := by\n  exact h\n'
BARE = '\ntheorem old_g.own (img : Mem) :\n    ∃ ans, Heard old_g.fn.u base s ans := by\n  exact h\n'
FAR = '"memset"'
ALL = {'old_f.fills0', 'old_f.vouched0', 'old_g.own'}


def why(text, good=ALL, names=()):
    return own.unbacked(text, 'old_g', good, set(names))


assert why(SURE % '' + OWN % '') == ''
assert why(PLAIN + OWN % '') == '' and why(PLAIN + BARE) == ''
assert 'old_f.fills0 was not accepted' in why(SURE % '' + OWN % '', ALL - {'old_f.fills0'})
assert 'old_f.vouched0 was not accepted' in why(SURE % '' + OWN % '', ALL - {'old_f.vouched0'})
assert 'does not say' in why(SURE % '' + BARE)
assert 'does not say' in why(PLAIN.replace(', fill := some (.lit 0)', '') + BARE)
assert 'does not say' in why('def x := A64Run.Known.memset\n' + BARE)
assert 'does not say' in why(SURE % '' + (OWN % '').replace('old_g.fn', 'old_h.fn'))
assert why(SURE % FAR + OWN % FAR, names=['contract:memset']) == ''
assert 'from memset' in why(SURE % FAR + OWN % FAR)
assert 'from old_f' in why(SURE % '' + OWN % '"old_f"', names=['contract:old_f'])

ONE = '''theorem old_f.fills%d : A64Safe.Fill.Fills .w [.x, .x] old_f.blocks %d (.lit 4) [] :=
  A64Safe.Fill.fills (by kernel_rfl)

def old_f.sure%d : A64Run.Deal := { name := "old_f" }

'''
LAST = '''theorem old_f.vouched%d (hk : old_f.linked img entry) : A64Safe.Fill.Vouched img [] entry old_f.sure%d := by

theorem old_f.sworn%d (hk : old_f.linked img entry) : A64Safe.Fill.Sworn img [] entry room s0 K old_f.sure%d :=
  ⟨h, old_f.vouched%d hk⟩

'''
CALLS = '\ntheorem old_g.own (img : Mem) :\n    (∃ ans, Heard old_g.fn.u base s ans) ∧ A64Safe.Fill.Backed img [] callee old_g.fn.u := by\n  exact h (old_f.sworn%d k0) (old_f.vouched%d k0)\n'
one, last, calls = (lambda k: ONE % (k, k, k)), (lambda k: LAST % ((k,) * 5)), (lambda k: CALLS % (k, k))
TWO = {'old_f.fills1', 'old_f.fills2', 'old_f.vouched2', 'old_f.sworn2', 'old_g.own'}
assert why(one(1) + one(2) + last(2) + calls(2), TWO) == ''
assert why(one(1) + last(1) + one(2) + last(2) + calls(2), TWO | {'old_f.vouched1', 'old_f.sworn1'}) == ''
for lost in ('fills1', 'fills2', 'vouched2'):
    assert f'old_f.{lost} was not accepted' in why(one(1) + one(2) + last(2) + calls(2), TWO - {'old_f.' + lost})
assert 'old_f.vouched1 was not accepted' in why(one(1) + last(1) + one(2) + last(2) + calls(1), TWO)
assert 'old_f.vouched2 was not accepted' in why(one(1) + last(1) + one(2) + calls(1), TWO - {'old_f.vouched2'} | {'old_f.vouched1'})

with tempfile.TemporaryDirectory() as top:
    for name, text in (('right', SURE % '' + OWN % ''), ('gone', SURE.partition('def old_f.sure0')[1] + (SURE % '').partition('def old_f.sure0')[2] + OWN % '')):
        os.mkdir(os.path.join(top, name))
        with open(os.path.join(top, name, 'old_g.lean'), 'w') as f:
            f.write(text)
    job = types.SimpleNamespace(a=types.SimpleNamespace(lean_limit=1), run_lean=lambda a, path: (ALL if 'fills0 :' in open(path).read() else ALL - {'old_f.fills0'}, {}, 0))
    assert own.Own.check(job, os.path.join(top, 'right'), 'old_g', set()) == ('', False)
    assert 'was not accepted' in own.Own.check(job, os.path.join(top, 'gone'), 'old_g', set())[0]
print('own callees: a caller without the proof that its callee writes the bytes is refused')
