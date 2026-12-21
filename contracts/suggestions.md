# Contract: suggestions (fact-driven source edits)

A suggestion is a diagnostic of severity `suggestion` (codes E15xx, area `suggest`): a fact the
compiler proved about the program allows a source edit, and the diagnostic carries that edit. It is
never a style rule or a guess. This file defines each class: its trigger, its edit, what the edit
keeps, and what it leaves out. The text of each code is in [diagnostics.toml](diagnostics.toml) and
[diagnostic-codes.md](diagnostic-codes.md); the commands are in [cli.md](cli.md) (`stave check
--suggest`, `stave fix`).

## Rules for every class

- **Opt-in.** Only `stave check --suggest[=SEL]` and `stave fix --suggest[=SEL]` run the classes.
  `check` and `build` without it never print a suggestion, and a suggestion never changes an exit
  status.
- **Facts, not heuristics.** A trigger is a decision of the type, borrow, or effect checker, or a
  check the compiler proved and removed. No threshold, no "likely".
- **An edit or nothing.** Every suggestion has a fix with at least one edit and states `preserves`.
  A fact with no edit is a report row (`stave effects`, `stave loops`), not a suggestion.
- **Clean programs only.** The classes run after a check with no error; a check with an error
  prints no suggestion.
- **Root package only.** Std, the runtime, and dependencies get none, and `stave fix` edits only
  the root package's files.
- **Generic fns are skipped.** A fact about the instances a program makes says nothing about the
  ones it may make later.
- **Optimization level never matters.** A trigger uses only facts every build mode has: debug and
  `--release` print the same suggestions.
- **Idempotent.** After its edit is applied the suggestion is gone, and a check of the edited
  program has no error (`stave fix` stops with exit 3 otherwise).

## What an edit keeps: `preserves`

Each fix states which runs of the program keep their behavior:

| `preserves` | The edit keeps | `stave fix` |
|---|---|---|
| `all` | every run: the same output, exit status, and traps | applies it when `exact` |
| `non-trapping` | every run that does not trap; a trap may move earlier or go | never applies it (planned: an explicit opt-in) |
| `none` | nothing is promised: the edit changes what the program promises others (a library's API) | never applies it; the author decides |

A diagnostic shape without `preserves` (every code outside E15xx except E0216 and E1411) is
unsaid; `stave fix` applies its fix when it is `exact`, as the registry defines `exact`.

## Selection

`--suggest` with no value selects every class except the **promises**: edits that strengthen
what a fn promises its callers. Those come only by name (`E1508`), with `promises`, or with `all`,
since a promise binds every later version of the fn.

## Classes

### E1508: promote a proved effect set to `without(alloc, trap)`

- **Trigger.** A non-generic `pub` fn or `pub` inherent method of the root package, not `test`,
  `kernel`, `dispatch`, or `extern`, with no `needs(..)` or `without(..)` clause, whose effect set
  on the `stave effects` route (every fn of the program, its trap facts from the checked IR after
  the removal of proven checks) has neither `alloc` nor `trap`. The route must accept the
  program: a refusal or a recursion it reports gives no suggestion. A fn the program never
  reaches is still checked, as `stave effects` does.
- **Edit.** Insert ` without(alloc, trap)` where the grammar puts the clause: after the return
  type, before the first `requires`, `ensures`, or the body.
- **Preserves.** `all`: a deny clause only adds a check, which the effect sets above already pass
  ("Suggestions and exact fixes" in [soundness.md](soundness.md)); the code and every run stay
  the same. Callers can only gain: a `fn(..) without(alloc, trap)` value converts to every weaker fn
  type.
- **Case `lib`.** In a library package (`kind = "lib"`) the clause becomes part of the API every
  downstream caller may rely on: the fix is `maybe` with `preserves = "none"`, and `stave fix`
  leaves it.
- **Not suggested.** A private fn (nothing outside can rely on the promise); a fn that already
  has a deny clause or a `needs(..)`; std and the runtime.

## Fixes of existing warnings

Two warnings carry `exact` fixes with `preserves = "all"` under the same rules; they print and
apply without `--suggest`:

- E0216 (a `requires` implied by the clauses before it): the edit cuts the conjunct with its
  `&&`, or the whole `requires(..)` when it is the clause's only conjunct. The check it removes was
  proved and removed already, so the code is the same.
- E1411 (`rec fn` on no call cycle): the edit cuts `rec` and the blanks after it, except in a
  generic fn, where an instance the program does not make yet may recurse.

## Tests

`tests/conformance/suggest/` holds a test per class and per fix: `//~ SUGGEST EXXXX` locates a
suggestion, `ARGS --suggest=SEL` selects classes, and a `<name>.stv.fixed` file holds the text
`stave fix` must produce ([conformance-annotations.md](conformance-annotations.md)).
