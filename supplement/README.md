# The length of group programs for AND

Jiachen Ren · Proof supplement · 18 December 2026

The theorem concerns a fixed finite group and an arbitrary final accepting set. At each level the program reads the bit named at that level. The list of names is fixed before the input is seen. Repeated reads and constant instructions are allowed.

## Theorem map

All names below are in the namespace `GroupAnd`. [verification.txt](verification.txt) records printed definitions, theorem types, transitive axioms and the replay count.

| Manuscript | Lean evidence | Scope |
|---|---|---|
| §2 | [Length](formal/Length.lean) · `ComputesAND`, `normalize_eval`, `rigid_of_and` | Evaluation is a product in program order. A subset flipped from all ones cannot have normalized product one unless the subset is empty. |
| §3, Lemma 2 | [SparseSelection](formal/SparseSelection.lean) · `choose_free` and [Word](formal/Word.lean) · `finish_unique`, `runs` | The directed degree bound gives an independent set. The first name to finish contributes a whole factor to the product. No commutativity assumption. |
| §3, Lemma 2 | [Cuts](formal/Cuts.lean) · `fracture`, `refine_one`, `simultaneous`, `Pieces.identity` | Valid blocks have a common nonempty ordered track. A one-piece certificate has no crossing at another selected name’s last occurrence. Concatenation joins certificates. The refined cut is common to every surviving track. Only the displayed recurrence is used. |
| §4, Lemma 3 | [Length](formal/Length.lean) · `frequency`, `few`, `finite_bound`, `all_groups` | A positive common exponent is allowed. The group cardinality discharges the power hypothesis unconditionally. Natural subtraction truncates at zero. |
| Theorem 1 | [Estimate](formal/Estimate.lean) · `exp_budget`, `cutoff`, `length_at`, `main` | For any fixed finite group and any real error in (0,1], a single threshold works for all larger input lengths, all programs and all final tests. Logs are natural. |

The variable order can depend on input length. It cannot depend on the values read. A permutation program acts by a right action in the interpretation in §1. That interpretation, the comparison with the literature, the search consequence in §4 and the construction in Proposition 4 are written arguments. The asymptotic lower bound has no dependence on Proposition 4.

## Reproduction

Use Python 3.9 or later, [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0) and [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0) with its matching packages built. In a fresh checkout of that tag, `lake exe cache get` can supply the build products. Run in the directory containing this file.

```text
python -B verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
python -B check.py
```

The verifier uses a temporary directory, compiles the five sources, prints the headline types and replays the local declarations over the imported libraries. It rejects local proof gaps, unexpected axioms and warnings. It relies on the Lean kernel and the indicated imports. The reported axiom set is `propext`, `Classical.choice`, `Quot.sound`. Counts include compiler-generated theorems. The replay program follows the author's earlier [Andreev supplement](https://doi.org/10.5281/zenodo.25335481).

The separate [finite checks](check.py) exhaust pairs of three-letter words over the symmetric group on three points and four-name cut patterns of the indicated multiplicities. For Proposition 4 they compare actual intervals with the predicted color of every pair in the printed examples, with direct monochromatic clique searches for examples of at most 120 names. A zero in the last column means no clique search was attempted. See [checks.txt](checks.txt). Finite tests do not prove the general construction.

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.
