# Review guide: Resolution of Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020)

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24638182](https://doi.org/10.5281/zenodo.24638182)
- **Source problem:** [arXiv:1905.00099](https://arxiv.org/abs/1905.00099)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 136 | `c879e2ec670934928bbb62e93c0a5ae4921eca16a66a25ff6ead69b338e571e0` |
| [`comparator.json`](comparator.json) | 19 | `aadaaae9ebc9a5aec442dc4284b63065683b021c45717a4c493d5dc0dc749f0b` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `PuleoMultithreshold.thresholdNumber_spec`, `PuleoMultithreshold.thresholdDim_spec`, `PuleoMultithreshold.classCt_ne_of_ne`, `PuleoMultithreshold.puleo_open_question_3_false`, `PuleoMultithreshold.puleo_open_question_2_true`, `PuleoMultithreshold.puleo_open_question_4_false`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Basic

/-!
# Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020)

This Challenge module states the definitions from Section 1 and the resolutions of Open Questions 2,
3, and 4 from Section 4 of Gregory J. Puleo, "Some results on multithreshold graphs",
*Graphs and Combinatorics* **36**(3) (2020), 913–919 (`doi:10.1007/s00373-020-02168-7`,
`arXiv:1905.00099`), importing Mathlib alone:

- `IsMultithresholdRep θ G r` and `IsMultithresholdWith θ G`: Puleo's Section 1 definition of a
  `(θ₁, ..., θₖ)`-threshold representation (`θ` strictly increasing, `G.Adj v w` iff
  `#{i : Fin k | θ i ≤ r v + r w}` is odd for `v ≠ w`).
- `FinGraph` and `classCt t`: the class `C_t` (`t > 1`) of finite simple `(-1, 1, t)`-threshold
  graphs, represented canonically up to isomorphism on `Fin n`.
- `IsKThreshold G k` and `thresholdNumber G` (`Θ(G)`): `k`-threshold graphs and minimum threshold
  count `sInf {k : ℕ | IsKThreshold G k}`.
- `IsThresholdGraph G`, `HasThresholdCover H m`, and `thresholdDim H` (`t(H)`, Cozzens–Leibowitz
  1984): edge covers by classical (`1`-)threshold graphs and minimum cover size.

## Compared Declarations
1. `thresholdNumber_spec`: calibration theorem verifying `IsKThreshold G (thresholdNumber G)` for
   every finite graph `G` on `Fin n` (confirming `sInf` is never taken over the empty set).
2. `thresholdDim_spec`: calibration theorem verifying `HasThresholdCover H (thresholdDim H)` for
   every finite graph `H` on `Fin n` (confirming `sInf` is never taken over the empty set).
3. `classCt_ne_of_ne`: for all `1 < t`, `1 < t'` with `t ≠ t'`, `classCt t ≠ classCt t'`.
4. `puleo_open_question_3_false`: negative resolution of Open Question 3 (`¬ OpenQuestion3`).
5. `puleo_open_question_2_true`: affirmative resolution of Open Question 2 (`OpenQuestion2`,
   uncountably many distinct classes `C_t` for `t > 1`).
6. `puleo_open_question_4_false`: negative resolution of Open Question 4 (`¬ OpenQuestion4`,
   `Θ(G)` is unbounded on `{G : t(Gᶜ) = 2}`).
-/

@[expose] public section

namespace PuleoMultithreshold

/-- Section 1 (Jamison–Sprague 2020; Puleo 2020): `r : V → ℝ` is a `(θ₁, ..., θₖ)`-threshold
representation of `G` if for all distinct `v ≠ w`, `G.Adj v w` holds iff `θ i ≤ r v + r w` holds
for an odd number of indices `i : Fin k`. -/
def IsMultithresholdRep {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (G : SimpleGraph V)
    (r : V → ℝ) : Prop :=
  ∀ v w : V, v ≠ w →
    (G.Adj v w ↔ Odd ((Finset.univ.filter fun i : Fin k ↦ θ i ≤ r v + r w).card))

/-- `G` is a `(θ₁, ..., θₖ)`-threshold graph if `θ` is strictly increasing and `G` admits a
`(θ₁, ..., θₖ)`-threshold representation. -/
def IsMultithresholdWith {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (G : SimpleGraph V) : Prop :=
  StrictMono θ ∧ ∃ r : V → ℝ, IsMultithresholdRep θ G r

/-- Canonical type of finite simple graphs on `{0, ..., n - 1}`. Every finite simple graph is
isomorphic to one in `FinGraph`, and multithreshold representability is isomorphism-invariant. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Section 4: the class `C_t` (`t > 1`) of finite simple `(-1, 1, t)`-threshold graphs. -/
def classCt (t : ℝ) : Set FinGraph :=
  {G : FinGraph | IsMultithresholdWith ![-1, 1, t] G.2}

/-- `G` is a `k`-threshold graph if `G` is `(θ₁, ..., θₖ)`-threshold for some strictly increasing
`θ : Fin k → ℝ`. -/
def IsKThreshold {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ θ : Fin k → ℝ, IsMultithresholdWith θ G

/-- The threshold number `Θ(G)` of `G`: the minimum `k : ℕ` for which `G` is `k`-threshold. -/
noncomputable def thresholdNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKThreshold G k}

/-- Classical (`1`-)threshold graph (Chvátal–Hammer 1977). -/
def IsThresholdGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsKThreshold G 1

/-- `H` has a threshold cover of size `m` if `H` is the edge union (`⨆`) of `m` threshold graphs on
the same vertex set `V`. -/
def HasThresholdCover {V : Type*} (H : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ T : Fin m → SimpleGraph V, (∀ i : Fin m, IsThresholdGraph (T i)) ∧ H = ⨆ i : Fin m, T i

/-- Cozzens–Leibowitz threshold dimension `t(H)`: the minimum `m : ℕ` for which `H` is an edge union
of `m` threshold graphs on `V`. -/
noncomputable def thresholdDim {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | HasThresholdCover H m}

/-- Section 4, Open Question 2: "Are there uncountably many distinct classes `C_t` (`t > 1`)?" -/
def OpenQuestion2 : Prop :=
  ¬ (classCt '' Set.Ioi (1 : ℝ)).Countable

/-- Section 4, Open Question 3: "Are there distinct real numbers `t, t' > 1` with `C_t = C_{t'}`?" -/
def OpenQuestion3 : Prop :=
  ∃ t t' : ℝ, 1 < t ∧ 1 < t' ∧ t ≠ t' ∧ classCt t = classCt t'

/-- Section 4, Open Question 4: "Is `Θ(G)` bounded on the class of graphs `G` with `t(Gᶜ) = 2`?" -/
def OpenQuestion4 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), thresholdDim Gᶜ = 2 → thresholdNumber G ≤ B

/-- Well-definedness calibration for `thresholdNumber`: every finite simple graph on `Fin n` admits
a `k`-threshold representation at `k = thresholdNumber G`. -/
theorem thresholdNumber_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsKThreshold G (thresholdNumber G) := by
  sorry

/-- Well-definedness calibration for `thresholdDim`: every finite simple graph on `Fin n` admits a
threshold cover of size `m = thresholdDim H`. -/
theorem thresholdDim_spec {n : ℕ} (H : SimpleGraph (Fin n)) :
    HasThresholdCover H (thresholdDim H) := by
  sorry

/-- Pairwise distinctness of the `(-1, 1, t)`-threshold classes `C_t` for all `t, t' > 1` with
`t ≠ t'`. -/
theorem classCt_ne_of_ne {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (hne : t ≠ t') :
    classCt t ≠ classCt t' := by
  sorry

/-- Negative resolution of Puleo (2020), Section 4, Open Question 3: no two distinct real numbers
`t, t' > 1` satisfy `C_t = C_{t'}`. -/
theorem puleo_open_question_3_false : ¬ OpenQuestion3 := by
  sorry

/-- Affirmative resolution of Puleo (2020), Section 4, Open Question 2: the family
`{C_t : t > 1}` of `(-1, 1, t)`-threshold graph classes is uncountable. -/
theorem puleo_open_question_2_true : OpenQuestion2 := by
  sorry

/-- Negative resolution of Puleo (2020), Section 4, Open Question 4: the threshold number `Θ(G)` is
unbounded on the class of finite simple graphs `G` satisfying `t(Gᶜ) = 2`. -/
theorem puleo_open_question_4_false : ¬ OpenQuestion4 := by
  sorry

end PuleoMultithreshold
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 proofs over Mathlib alone (axioms propext, Classical.choice, and Quot.sound) of all six statements in Challenge.lean: well-definedness of thresholdNumber and thresholdDim on finite simple graphs, pairwise distinctness C_t ≠ C_{t'} for all distinct t, t' > 1, negative resolution of Open Question 3, affirmative resolution of Open Question 2, and negative resolution of Open Question 4. Open Question 1 of Puleo (2020) is not addressed.
- **Statement divergences from source paper:** Every graph in Jamison–Sprague (2020) and Puleo (2020) is a finite simple undirected graph; following standard practice in Mathlib, finite simple graphs are represented up to isomorphism on Fin n via FinGraph = Σ n : ℕ, SimpleGraph (Fin n), since both multithreshold representability and threshold dimension are isomorphism-invariant. The invariants thresholdNumber and thresholdDim are defined via Nat.sInf; the compared calibration theorems thresholdNumber_spec and thresholdDim_spec verify that the underlying sets are nonempty for every G : SimpleGraph (Fin n), so Nat.sInf never evaluates on the empty set.

## 3. Proof architecture and module map

Total Lean source: **6 modules** (**2,322 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 136 | Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020) — `IsMultithresholdRep` (L50), `IsMultithresholdWith` (L57), `FinGraph` (L62), `classCt` (L65), `IsKThreshold` (L70), `thresholdNumber` (L74), +12 more |
| [`PuleoMultithreshold/BoundednessOQ4.lean`](PuleoMultithreshold/BoundednessOQ4.lean) | 802 | Boundedness of `Θ(G)` When `t(Gᶜ) = 2` (Puleo 2020, Open Question 4) — `isThresholdGraph_iff` (L45), `isThresholdGraph_bot` (L60), `isThresholdGraph_top` (L64), `isThresholdGraph_compl` (L68), `isThresholdGraph_compl_iff` (L99), `IsKThreshold.succ` (L103), +11 more |
| [`PuleoMultithreshold/ClassesCt.lean`](PuleoMultithreshold/ClassesCt.lean) | 1244 | Resolution of Puleo (2020), Open Questions 2 & 3 on Multithreshold Graph Classes `C_t` — `IsMultithresholdRep` (L32), `IsMultithresholdWith` (L38), `IsMinusOneOneTRep` (L43), `IsMinusOneOneTThreshold` (L49), `FinGraph` (L54), `classCt` (L58), +29 more |
| [`PuleoMultithreshold/Statement.lean`](PuleoMultithreshold/Statement.lean) | 78 | Problem Definitions: Open Questions 2, 3, and 4 of Puleo (2020) — `IsMultithresholdRep` (L25), `IsMultithresholdWith` (L32), `FinGraph` (L37), `classCt` (L40), `IsKThreshold` (L45), `thresholdNumber` (L49), +6 more |
| [`PuleoMultithreshold.lean`](PuleoMultithreshold.lean) | 9 | Top-Level Entry Point (`PuleoMultithreshold`) |
| [`Solution.lean`](Solution.lean) | 53 | Solution: Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020) — `classesCt_eq_classCt` (L25), `classCt_ne_of_ne` (L32), `puleo_open_question_3_false` (L40), `puleo_open_question_2_true` (L46) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms PuleoMultithreshold.thresholdNumber_spec\n#print axioms PuleoMultithreshold.thresholdDim_spec\n#print axioms PuleoMultithreshold.classCt_ne_of_ne\n#print axioms PuleoMultithreshold.puleo_open_question_3_false\n#print axioms PuleoMultithreshold.puleo_open_question_2_true\n#print axioms PuleoMultithreshold.puleo_open_question_4_false'
```
