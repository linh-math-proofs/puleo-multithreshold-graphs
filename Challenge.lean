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
