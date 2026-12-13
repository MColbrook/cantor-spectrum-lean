# Verification

The six numbered results are proved in `Solution.lean`. The comparison targets comprise 30 theorems and two definitions. The latter specify the Schrödinger operator and the closed tensor sum through their domain and graph properties. The release keeps the exact reviewed Challenge and Solution.

| Input | SHA-256 |
|---|---|
| `Challenge.lean` | `acdd6e466fc6e7d6bb08313b0bb82a361ae8fb63b75536745226e306ef4a5721` |
| `Solution.lean` | `e084977d855eb4588b55dfd3545b40dd9b9bb6eaec6244623cacfdd50fcafc2e` |
| `comparator.json` | `3be059784af253c613581113e2b6c2abfc758d00e80afe6b374b1c32da502435` |
| `formalization.yaml` | `4922f8bc1fa3998962fef6b787b5b95483ab96b33b16e9a9f78acab160cd2d16` |

## Release build and axiom checks

Run these commands from the repository root with the pinned Linux toolchain on PATH. All ten cached Git dependencies had clean tracked files and matched the revisions in `lake-manifest.json`. The release check reused compiled imports for the included supporting modules and rebuilt the three root modules. The isolated Linux replay had networking disabled.

```sh
lean --version
lake --version
python3 scripts/audit_sources.py
lake build
lake env lean Solution.lean
lake env lean Cantor/MainAssembly/TransitionCorollary.lean
```

All commands exited 0. Selected output follows.

```text
Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)
Lake version 5.0.0-src+0b77e12 (Lean version 4.37.0-rc1)
Proof source and input hashes match for 1247 Lean files and 4 configuration files.
Source checks passed. 30 theorem and 2 definition holes in Challenge only.
Build completed successfully (17723 jobs).
```

All 1,247 released Lean source hashes match the accepted source inventory. The input manifest includes those sources, the toolchain selector, the Lake configuration and dependency manifest, and the submitter's Comparator configuration. The source scan checks for Lean placeholders, unproved custom axiom declarations and native decision tactics. The 32 deliberate holes occur in the separate Challenge specification. [Proof input hashes](proof-inputs.sha256)

Lean printed the axioms of all 32 selected declarations. Each uses only `propext`, `Classical.choice` and `Quot.sound`, or a subset. The separate transition/energy-shift check printed the axioms of five further declarations under the same restriction. These five are outside the 32 Comparator targets. [Solution output](axioms.txt) · [Transition and energy-shift output](transition-axioms.txt)

## Strict Comparator and independent kernels

The following command exited 0 in the network-isolated release checkout on Linux with bubblewrap 0.6.1. The script runs the pinned toolchain's `lake comparator` on a temporary copy of `comparator.json` that identifies the bundled `nanoda_bin` and `con-ron` executables. It retains the sandbox, the default Lean kernel, the permitted axiom list, and every theorem and definition target. [Full, unedited output](comparator.txt)

```sh
bash scripts/verify-comparator.sh
```

```text
Running con-ron kernel on solution
con-ron: accepted 103454 declarations (--verified)
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Numerical bounds

The formal proofs derive the geometric-series value \(1/16\), the density constants \(7/16\) and \(7/32\), the strict norm and measure budgets, and the logarithmic and stretched-exponential cover estimates symbolically. The implementation uses Mathlib's proof-producing `norm_num`, `ring`, `linarith` and `nlinarith` tactics and its real-analysis theorems. The Lean kernel checks their proof terms with Mathlib at `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` and Tau Ceti at `2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0`. [Constants](../Cantor/Constants.lean) · [Pinned dependencies](../lake-manifest.json)

## Metadata validation

The project title was updated to include "in Lean" on 13 December 2026. The subsequent Palomar revision expanded the source list and added the one-dimensional thin-spectrum construction to the public abstract. The revised metadata passed the pinned v0.4 schema check. The table above gives its current hash. The output below records the original validation.

The metadata passed the standalone upstream v0.4 JSON Schema in an offline check with Python 3.10.12, PyYAML 5.4.1 and jsonschema 3.2.0. To repeat it, supply a local copy of the same upstream schema. The script checks its SHA-256 before validation. [Upstream v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json)

```sh
python3 scripts/validate_metadata.py /path/to/v0.4.schema.json
```

```text
formalization.yaml SHA-256: 0889acc3c0d942ab2f1038a9b38612f1aac6612497b81b5502a4648825bbf299
Upstream v0.4 schema SHA-256: 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce
Metadata validation passed.
```

## Palomar intake checks

[Palomar run 49084005836](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49084005836) stopped before proof checking because the Lake manifest used a custom package directory. The Lakefile and manifest now use `.lake/packages`, as required by the [verifier used in that run](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/scripts/verify_submission.py#L2004-L2026). Only the two Lake file hashes changed in the proof input inventory. The build and kernel results above are from the original release, with the same Lean sources and ten dependency revisions.

`Challenge.lean` has 430 lines and 19,834 bytes. It satisfies both source caps of 1,000 lines and 100 KiB and exceeds the 300-line advisory threshold. These limits come from the locally preserved policy at revision `948d98a183daabdf3936c9524d3900ebe896d790`. The offline environment lacked the compatible Challenge HTML renderer, so rendering and its 8 MiB per-file limit were not tested. Public repository and registry intake checks require the uploaded project. [Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md)

## Scope

The kernel checks the formal statements and their proof dependencies. The match to the manuscript is addressed by the author's declaration and the separately identified AI reviews. The inverse-spectral theorem proves the existence result the paper uses. The general parametrization theorem for all reflectionless operators, historical priority and bibliographic accuracy lie outside the verification. [Review records](../reviews/) · [Author declaration](../formalization.yaml)
