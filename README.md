# Reading a classified Alloy file

The dataset version is recorded in [VERSION](VERSION). Release history and the
versioning policy (in an HTML comment) are in [CHANGELOG.md](CHANGELOG.md).
Each release is identified by an annotated Git tag such as `v1.0.0`.
For reproducible experiments, record both the dataset version and Git commit.

Each categorized `.als` file evaluates one student's answer to one exercise
invariant, using that exercise's oracle, assumptions, and scope.

Files are organized under `alloy4fun_classified/` as
`alloy4fun_classified/<model>/<invariant>/<classification>/<submission ID>.als`.
For example, `alloy4fun_classified/productionLine_v1/Inv1/underconstrained/2g7kFa3PuxKWmCWp2.als`
evaluates the student's `Inv1` answer. The filename is the dataset submission ID.

## Run the example from the terminal

After cloning the GitHub repository, open a terminal in the repository root
(the directory containing this README). Java must be installed. The Alloy 6.2.0
CLI jar is at `tools/alloy/org.alloytools.alloy.dist-6.2.0.jar`. Run:

```bash
java -jar tools/alloy/org.alloytools.alloy.dist-6.2.0.jar exec \
  -c 'ODD_*' -s sat4j -t none \
  -o "/tmp/alloy-example-$(date +%s)" \
  "alloy4fun_classified/productionLine_v1/Inv1/underconstrained/2g7kFa3PuxKWmCWp2.als"
```

`-c 'ODD_*'` runs all four generated commands. `-t none` suppresses instance
listings while showing SAT/UNSAT results. The output directory under `/tmp`
stores the execution receipt.

The example produces these results (Alloy also displays progress information):

```text
ODD_feasible    SAT
ODD_under       SAT
ODD_over        UNSAT
ODD_correct     SAT
```

This means **underconstrained**: the student accepts an instance that the oracle
rejects. `ODD_correct` is a check, so its SAT result means a counterexample was
found. The classification table below explains the other result combinations.
To run another categorized file, replace the quoted `.als` path in the command.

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
