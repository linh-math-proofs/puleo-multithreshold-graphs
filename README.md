# Resolution of Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24638182](https://doi.org/10.5281/zenodo.24638182)  
**Source Problem:** [arXiv:1905.00099](https://arxiv.org/abs/1905.00099)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Complete, sorry-free Lean 4 / Mathlib formalization resolving Open Questions 2, 3, and 4 from Section 4 of Gregory J. Puleo, "Some results on multithreshold graphs", Graphs and Combinatorics 36(3) (2020), 913–919 (arXiv:1905.00099). Letting C_t (t > 1) denote the class of finite simple (-1, 1, t)-threshold graphs, we prove that C_t ≠ C_{t'} for all distinct real numbers t, t' > 1 (answering Open Question 3 negatively) and hence that there are uncountably many distinct classes C_t (answering Open Question 2 affirmatively). For Open Question 4, letting G_m be the 2m²-vertex bipartite dominance graph on [m]² ⊔ [m]², we prove that the Cozzens–Leibowitz threshold dimension satisfies t(G_mᶜ) = 2 while the multithreshold number Θ(G_m) grows without bound as m → ∞ (answering Open Question 4 negatively). Two accompanying calibration theorems verify that the infima defining Θ(G) and t(H) are attained on every finite simple graph on Fin n.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (2,322 lines total), including the 136-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (136 lines, SHA-256 `c879e2ec67093492…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `PuleoMultithreshold.thresholdNumber_spec` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `PuleoMultithreshold.thresholdDim_spec` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `PuleoMultithreshold.classCt_ne_of_ne` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `PuleoMultithreshold.puleo_open_question_3_false` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `PuleoMultithreshold.puleo_open_question_2_true` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `PuleoMultithreshold.puleo_open_question_4_false` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Scope:** Complete, sorry-free Lean 4 proofs over Mathlib alone (axioms propext, Classical.choice, and Quot.sound) of all six statements in Challenge.lean: well-definedness of thresholdNumber and thresholdDim on finite simple graphs, pairwise distinctness C_t ≠ C_{t'} for all distinct t, t' > 1, negative resolution of Open Question 3, affirmative resolution of Open Question 2, and negative resolution of Open Question 4. Open Question 1 of Puleo (2020) is not addressed.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `c879e2ec67093492…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/puleo-multithreshold-graphs
cd puleo-multithreshold-graphs
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms PuleoMultithreshold.thresholdNumber_spec\n#print axioms PuleoMultithreshold.thresholdDim_spec\n#print axioms PuleoMultithreshold.classCt_ne_of_ne\n#print axioms PuleoMultithreshold.puleo_open_question_3_false\n#print axioms PuleoMultithreshold.puleo_open_question_2_true\n#print axioms PuleoMultithreshold.puleo_open_question_4_false'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`PuleoMultithreshold/BoundednessOQ4.lean`](PuleoMultithreshold/BoundednessOQ4.lean), [`PuleoMultithreshold/ClassesCt.lean`](PuleoMultithreshold/ClassesCt.lean), [`PuleoMultithreshold/Statement.lean`](PuleoMultithreshold/Statement.lean), [`PuleoMultithreshold.lean`](PuleoMultithreshold.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_puleo_multithreshold_graphs,
  author       = {Linh V. H. Le},
  title        = {Resolution of Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020)},
  year         = {2026},
  doi          = {10.5281/zenodo.24638182},
  url          = {https://doi.org/10.5281/zenodo.24638182}
}
```
