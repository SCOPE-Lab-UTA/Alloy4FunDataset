# Dataset changelog

<!--
Dataset version policy: MAJOR.MINOR.PATCH
- MAJOR: Changes that break existing workflows, including directory renames, record format changes, or changes to the meaning of classification categories.
- MINOR: Adds submissions, exercises, or metadata while preserving the existing structure and classification meanings.
- PATCH: Corrects individual files, classification labels, or metadata without changing the structure or classification meanings.
- Increment the highest applicable component and reset lower components to zero.
- Routine documentation edits do not require a dataset version bump.
- For a release, update VERSION and this changelog together, commit the changes, then create an annotated vMAJOR.MINOR.PATCH tag on that commit.
- Published tags are immutable; publish corrections as a new version.
- Record both the dataset version and Git commit in experiment records.
-->

## 1.0.0 — 2026-12-22

- Establish the first versioned snapshot of the classified Alloy4Fun dataset.
- Store classified Alloy files under
  `alloy4fun_classified/<model>/<invariant>/<classification>/<submission ID>.als`.
- Include classification overview and summary files and the Alloy 6.2.0 runtime.
- Document the terminal command for running a classified example.

Changes made before this baseline are recorded in Git history.
