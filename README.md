# On Three Open Questions of Puleo on Multithreshold Graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24638182.svg)](https://doi.org/10.5281/zenodo.24638182)

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf)  
**Typeset Note (PDF):** [`NOTE.pdf`](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))  
**Palomar Challenge Statements (Mathlib-only):** [`Challenge.lean`](Challenge.lean) ([`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml))  
**Lean 4 Proofs:** [`Solution.lean`](Solution.lean), [`PuleoMultithreshold/ClassesCt.lean`](PuleoMultithreshold/ClassesCt.lean), & [`PuleoMultithreshold/BoundednessOQ4.lean`](PuleoMultithreshold/BoundednessOQ4.lean) (`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`)

## Overview

This repository contains self-contained mathematical proofs ([`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex)) and machine-checked Lean 4 formalizations resolving **Open Questions 2, 3, and 4** from Section 4 of Gregory J. Puleo, *"Some results on multithreshold graphs"*, *Graphs and Combinatorics* **36**(3) (2020), 913–919 (`doi:10.1007/s00373-020-02168-7`, `arXiv:1905.00099`):

1. **Open Question 3 (Negative) & Open Question 2 (Affirmative):** Let $C_t$ ($t > 1$) denote the class of finite simple $(-1, 1, t)$-threshold graphs. For all $1 < t < t'$, we prove $C_t \neq C_{t'}$ (`PuleoMultithreshold.classCt_ne_of_ne`, `PuleoMultithreshold.puleo_open_question_3_false`). Consequently there are $2^{\aleph_0}$ distinct classes $C_t$ (`PuleoMultithreshold.puleo_open_question_2_true`).
2. **Open Question 4 (Negative):** Let $G_m$ ($m \ge 2$) be the $2m^2$-vertex bipartite dominance graph on $[m]^2 \sqcup [m]^2$ with cross-edges $a_{i,j} b_{p,q} \iff (p \ge i \land q \ge j)$. Then $G_m = T_1 \cap T_2$ is the intersection of two threshold graphs with $t(\overline{G_m}) = 2$, while $(m+1)/2 \le \Theta(G_m) \le 2m$. Thus $\Theta(G)$ is unbounded on $\{G : t(\overline{G}) = 2\}$ (`PuleoMultithreshold.puleo_open_question_4_false`), and by complementation $\Theta(H)$ is also unbounded on $\{H : t(H) = 2\}$.
3. **Definition Calibration:** Every finite simple graph on `Fin n` achieves its `Nat.sInf` threshold number and threshold dimension (`PuleoMultithreshold.thresholdNumber_spec`, `PuleoMultithreshold.thresholdDim_spec`), ensuring neither invariant ever evaluates `sInf` on the empty set.

## Reproducing the Note & Lean 4 Verification

Requires [`tectonic`](https://tectonic-typesetting.github.io/) for the PDF note and [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0`) for Lean:

```bash
tectonic NOTE.tex
lake exe cache get
lake build
lake env leanchecker
```

All Lean source files use the Lean 4 module system, compile with zero `sorry`s outside the deliberate statement placeholders of [`Challenge.lean`](Challenge.lean), and depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Verification and Acknowledgments

AI tools alongside formal and computational checks were used in working out and verifying the results in this repository, mechanically checked against [`Challenge.lean`](Challenge.lean) using Lean's kernel, `leanchecker`, and `leanprover/comparator` + `NanoDa`.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
