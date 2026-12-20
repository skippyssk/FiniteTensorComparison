# What the local checks cover

This is a self-contained Lean project for four finite results. The full research proof also treats arbitrary sets of sites and a correspondence of prices. Only the four names in [comparator.json](comparator.json) belong to this submission.

## Statement integrity

| Audit | Observation |
|---|---|
| [Challenge](Challenge.lean) | 202 physical lines, 9,215 UTF-8 bytes. Its sole direct import is Mathlib. All definitions are given explicitly. |
| [Solution](Solution.lean) | Imports the proof development. There is no import of the Challenge. All four theorems have proofs. |
| Comparison | Four theorem targets and zero definition holes. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| Source tree | 110 Lean files, each using the module system. No compiled objects, separate source repositories or local path dependencies are needed. |
| Mathlib | [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with the full [Lake manifest](lake-manifest.json) committed. |
| Metadata | Checked against the [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json) and Palomar's [submission contract](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/scripts/submission_contract.py), including the registry taxonomy tables. |

[PacketStatement.lean](PacketStatement.lean) and the Challenge put the rational and integral definitions together. The order matters for Lean's automatically generated proof of a numeral instance. Splitting the definitions across modules gave the same mathematical expression with different internal names. An earlier strict comparison correctly rejected that version. This revision retains full comparison of every definition used in the statement. It does not allow the Solution to choose their values.

## Proof checks

The checks used the official Lean 4.36.0 Linux toolchain, a separate local build and the normal bubblewrap sandbox. The [script](verify.sh) supplies the toolchain's own checker binaries via a temporary configuration. The submitted configuration contains no external checker commands.

1. Comparator builds the standalone statement and the solution separately. The four expected warnings in Challenge correspond to the four questions. There are no proof holes in Solution.
2. Comparator checks the exported types and fixed definitions. The Lean kernel, con-ron and NanoDa must all accept the proof in this local run. See [the clean build transcript](checks/comparator.txt).
3. The metadata, theorem list, source hashes, file limits and licence were checked again on a fresh Git checkout. [Check summary](checks/preflight.txt).

The registry has not run these checks. Neither registration nor independent human review is implied. The [submission guide](https://palomar-registry.org/how-to-submit) describes the remaining hosted steps.

## Source correspondence

[Source map](source-map.json) records SHA-256 values for all 108 imported modules before and after preparation. The two additional files are Challenge and Solution.

- **72 OpenAI modules.** Checked against the pinned Git objects. [Compatibility.diff](Compatibility.diff) records three adjustments to build on Lean 4.36, using the upstream layout rooted at `lean/`. The submitted files already include those edits and identify modified files.
- **18 modules from the Sernau rewrite.** Checked against the pinned Git objects. The module port adds public imports, exposes declaration bodies where required and records the modification. [Attribution](ATTRIBUTION.md) describes the source distribution.
- **18 comparison modules.** Taken from the native development. The port also exposes a helper called `value` in Spectrum. PacketStatement imports Mathlib and appends the integral definitions used in the independent Challenge. Its original rational definitions remain identical to those in the native proof.

The v0.4 schema used for this check had SHA-256 `251bf810801c69c771db60a139854acb8bffb4a9903c7d7d4291d781215c19c2`. The registry metadata validator had SHA-256 `264b7da57bd099b7cd4da15b580b32978671a60b8b396c60920f584176224cc3`. Registry policy and supported toolchains may change.

## Review revision

The [verified source snapshot](https://github.com/skippyssk/FiniteTensorComparison/tree/3cc282e0e2580efd0e5244d38565b9c52224305d) predates the related-work discussion. The only changes are documentation, a bibliographic entry in the metadata and the refreshed checksums. The metadata was validated again after the addition. All 110 Lean sources, the Lake configuration, the toolchain pin, the checker script, the Comparator configuration and the proof transcripts are unchanged. The [native snapshot](https://github.com/skippyssk/RationalTensorBridge/tree/51844918e9e6af4216582a8591165914e812b4fa) supplies the comparison source hashes in the source map.
