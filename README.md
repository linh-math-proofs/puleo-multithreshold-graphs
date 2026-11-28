# On Three Open Questions on Multithreshold Graphs

**Author:** Vo Hong Linh Le  
**Paper & Human Proofs:** [`NOTE.md`](NOTE.md)  
**Lean 4 Problem Statements (<80 lines):** [`PuleoMultithreshold/Statement.lean`](PuleoMultithreshold/Statement.lean)  
**Lean 4 Proofs:** [`PuleoMultithreshold/ClassesCt.lean`](PuleoMultithreshold/ClassesCt.lean) & [`PuleoMultithreshold/BoundednessOQ4.lean`](PuleoMultithreshold/BoundednessOQ4.lean) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`)

## Overview

This repository contains self-contained mathematical proofs (`NOTE.md`) and machine-checked Lean 4 formalizations resolving **Open Questions 2, 3, and 4** from Section 4 of Gregory J. Puleo, *"Some results on multithreshold graphs"*, *Graphs and Combinatorics* **36**(3) (2020), 913–919 (`doi:10.1007/s00373-020-02168-7`, `arXiv:1905.00099`):

1. **Open Question 3 (Negative) & Open Question 2 (Affirmative):** Let $C_t$ ($t > 1$) denote the class of finite simple $(-1, 1, t)$-threshold graphs. For all $1 < t < t'$, we prove $C_t \neq C_{t'}$. Hence there are $2^{\aleph_0}$ distinct classes $C_t$ (`PuleoMultithreshold.ClassesCt.puleo_open_question_3_false`, `PuleoMultithreshold.ClassesCt.puleo_open_question_2_true`).
2. **Open Question 4 (Negative):** Let $G_m$ ($m \ge 2$) be the $2m^2$-vertex bipartite dominance graph on $[m]^2 \sqcup [m]^2$ with cross-edges $a_{i,j} b_{p,q} \iff (p \ge i \land q \ge j)$. Then $G_m = T_1 \cap T_2$ is the intersection of two threshold graphs with $t(\overline{G_m}) = 2$, while $(m+1)/2 \le \Theta(G_m) \le 2m$. Thus $\Theta(G)$ is unbounded on $\{G : t(\overline{G}) = 2\}$ (`PuleoMultithreshold.BoundednessOQ4.puleo_open_question_4_false`), and by complementation $\Theta(H)$ is also unbounded on $\{H : t(H) = 2\}$.

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1`):

```bash
lake exe cache get
lake build
lake env leanchecker
```

`lake build` compiles both formalizations with zero `sorry`s and prints `#print axioms` for all three main theorems (`[propext, Classical.choice, Quot.sound]`).

## Methodology

The constructions, proofs, and Lean 4 formalizations were developed using an AI-assisted mathematical search and verification workflow (Claude Opus and Gemini) directed and verified by the author.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
