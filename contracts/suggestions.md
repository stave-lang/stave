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
  A fact with no edit is a report row (`stave effects`, `stave loops`, `stave bounds-report`,
  `stave trap-report`), not a suggestion.
- **Clean programs only.** The classes run after a check with no error; a check with an error
  prints no suggestion.
- **Root package only.** Std, the runtime, and dependencies get none, and `stave fix` edits only
  the root package's files.
- **Generic fns are skipped.** A fact about the instances a program makes says nothing about the
  ones it may make later.
- **Optimization level never matters.** A trigger uses only facts every build mode has: debug and
  `--release` print the same suggestions.
- **Idempotent.** After its edit is applied the suggestion is gone, and a check of the edited
  program has no error it did not have before (`stave fix` stops with exit 3 otherwise).
- **One target.** The facts are those of the checked target; `stave fix` names it in its summary
  line. Another target (its own dependencies, its own `usize`) may decide otherwise.

## What an edit keeps: `preserves`

Each fix states which runs of the program keep their behavior:

| `preserves` | The edit keeps | `stave fix` |
|---|---|---|
| `all` | every run: the same output, exit status, and trap kind; only the source text and positions a trap or contract-failure message prints may change | applies it when `exact` |
| `non-trapping` | every run that does not trap; a trap may move earlier or go | never applies it (planned: an explicit opt-in) |
| `none` | nothing is promised: the edit changes what the program promises others (a library's API) | never applies it; the author decides |

A diagnostic shape without `preserves` (every code outside E15xx except E0216 and E1411) is
unsaid; `stave fix` applies its fix when it is `exact`, as the registry defines `exact`.

`all` is not byte-identical behavior. An edit moves the text after it, so a panic printed by a
later trap names another column or line, and a cut `requires` conjunct no longer appears in the
`requires(..)` text a contract failure prints. The instructions stay the same; the site table
that maps a trap to its position may differ.

## Selection

`--suggest` with no value selects every class except the **promises**: edits that strengthen
what a fn promises its callers. Those come only by name (`E1508`), with `promises`, or with `all`,
since a promise binds every later version of the fn.

## Classes

### E1508: promote a proved effect set to `without(alloc, trap)`

- **Trigger.** A non-generic `pub` fn or `pub` inherent method of the root package, not `test`,
  `kernel`, `dispatch`, `extern`, or the entry `main`, with no `needs(..)` or `without(..)` clause,
  no fn-typed parameter, and no path naming it other than as the callee of a call, whose effect set
  on the `stave effects` route (every fn of the program, its trap facts from the checked IR after
  the removal of proven checks) has neither `alloc` nor `trap`. The route must accept the
  program: a refusal or a recursion it reports gives no suggestion. A fn the program never
  reaches is still checked, as `stave effects` does.
- **Edit.** Insert ` without(alloc, trap)` where the grammar puts the clause: after the return
  type, before the first `requires`, `ensures`, or the body. A return type that is a fn type
  behind nothing but `&`, `*`, `mut`, `const` (`-> fn(u32) -> u32`) would take the clause as its
  own (E0030): the edit parenthesizes it, `-> (fn(u32) -> u32) without(alloc, trap)` (cases
  `fn-ret`, `lib-fn-ret`). With a `from` in a fn-type return type there is no suggestion.
- **Preserves.** `all`: a deny clause only adds a check, which the effect sets above already pass
  ("Suggestions and exact fixes" in [soundness.md](soundness.md)); the instructions and every run
  stay the same. The clause changes the fn's type, so a fn whose type the program observes is not
  suggested: one named as a value (a `let`, an assignment, an array, an `if` arm, an argument, a
  `static`) would change the type inferred for that value and every place it flows; one with a
  fn-typed parameter is specialized per fn value it is given, and a value it has no instance for
  yet is not checked. A direct call observes only the effects, which do not change.
- **Case `lib`.** In a library package (`kind = "lib"`) the clause becomes part of the API every
  downstream caller may rely on: the fix is `maybe` with `preserves = "none"`, and `stave fix`
  leaves it.
- **Not suggested.** A private fn (nothing outside can rely on the promise); a fn that already
  has a deny clause or a `needs(..)`; std and the runtime; the cases under Preserves.

## Fixes of existing warnings

Two warnings carry `exact` fixes with `preserves = "all"` under the same rules; they print and
apply without `--suggest`:

- E0216 (a `requires` implied by the clauses before it): the edit cuts the conjunct with its
  `&&`, or the whole `requires(..)` when it is the clause's only conjunct. The check it removes was
  proved and removed already, so the code is the same.
- E1411 (`rec fn` on no call cycle): the edit cuts `rec` and the blanks after it, except in a
  generic fn, where an instance the program does not make yet may recurse, and in a library's fn
  that is `pub`, takes a fn value, or reaches a call through a fn value of any origin (a param, a
  field, a capture) (case `lib`, no fix): a caller outside the library may close a cycle through
  it, by a fn it passes in or stores. In a program with an error there is no fix either (case
  `errors`): a body with an error has no calls in the graph, so a cycle through it is not seen.

Neither cut deletes a comment: a cut whose bytes hold one carries no edit, and its fix is a
placeholder.

## Tests

`tests/conformance/suggest/` holds a test per class and per fix: `//~ SUGGEST EXXXX` locates a
suggestion, `ARGS --suggest=SEL` selects classes, and a `<name>.stv.fixed` file holds the text
`stave fix` must produce ([conformance-annotations.md](conformance-annotations.md)).
