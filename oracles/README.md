# Reading a classified Alloy file

Each categorized `.als` file evaluates one student's answer to one exercise
invariant, using that exercise's oracle, assumptions, and scope.

Files are organized as `<model>/<invariant>/<classification>/<submission ID>.als`.
For example, `productionLine_v1/Inv1/underconstrained/2g7kFa3PuxKWmCWp2.als`
evaluates the student's `Inv1` answer. The filename is the dataset submission ID.

## Names inside the file

| Name or term | Meaning |
|---|---|
| `sig`, fields, and `fact` | Define the objects, relations, and assumptions of the model. |
| `pred Inv1` | The student's formula for invariant 1. An empty predicate body is true and imposes no restriction. |
| `pred Inv1o` | The oracle formula for invariant 1, supplied by the exercise. The suffix is the letter **o**, meaning oracle. |
| `check Inv1OK` | An original exercise command checking the student answer against the oracle under the exercise assumptions. `OK` is part of the command's name, not a stored result. |
| `Inv4o` versus `Inv4OK` | The oracle for invariant 4 versus its checking command. These are separate names. |
| `//SECRET` | An original dataset comment marking hidden exercise content, such as an oracle or feedback declaration. |
| `ShouldBeRejected` / `ThisShouldBeRejected` | Original feedback markers for an instance the student accepts but the oracle rejects. |
| `ShouldBeAccepted` / `ThisShouldBeAccepted` | Original feedback markers for an instance the student rejects but the oracle accepts. |
| `ODD_` | Prefix added by our scripts for Output Directed Debugging comparisons. |

Names vary across exercises. Examples include `inv1`, `inv1o`, `prop1`,
`prop1oracle`, and checks ending in `ok`. Alloy names are case-sensitive.

A file can contain other saved answers and their oracles. For a file in `Inv1/`,
the generated `ODD_student` predicate selects `Inv1`. The comparison context may
use other oracle predicates as assumptions. Each command executes when selected.

## Generated comparisons

| Predicate or command | Meaning |
|---|---|
| `ODD_student` | Calls the selected student's predicate. |
| `ODD_oracle` | Calls its matching oracle predicate. |
| `ODD_context` | Contains the original comparison assumptions and any feedback conditions. |
| `run ODD_feasible` | Looks for an instance satisfying the context. |
| `run ODD_under` | Looks for `context and student and not oracle`. |
| `run ODD_over` | Looks for `context and not student and oracle`. |
| `check ODD_correct` | Looks for a counterexample to equivalence within the context. |

`SAT` means an instance was found. `UNSAT` means none exists within the scope.
For a **check**, a SAT instance is a counterexample.

Assuming `ODD_feasible` is SAT and the results pass validation:

| `ODD_under` | `ODD_over` | Classification |
|---|---|---|
| UNSAT | UNSAT | Correct |
| SAT | UNSAT | Underconstrained |
| UNSAT | SAT | Overconstrained |
| SAT | SAT | Both |

For the example file above, `ODD_under` is SAT and `ODD_over` is UNSAT, giving
**underconstrained**. `ODD_correct` is SAT because an equivalence counterexample exists.

Common symbols include `and` (both conditions), `not` / `!` (negation), and
`iff` / `<=>` (equivalence). A bound such as `for 3` limits the search size,
subject to Alloy's signature multiplicities and other scope settings. All
classifications apply within the file's exercise assumptions and scope.
