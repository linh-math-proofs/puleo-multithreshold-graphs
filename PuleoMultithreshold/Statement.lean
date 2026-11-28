import Mathlib

/-!
# Problem Statements: Open Questions 2, 3, and 4 of Puleo (2020)

Source: Gregory J. Puleo, "Some results on multithreshold graphs",
*Graphs and Combinatorics* **36**(3) (2020), 913–919 (`arXiv:1905.00099v1`), Section 4.
This 75-line file contains only the definitions from Section 1 and the three target statements;
the proofs are in `PuleoMultithreshold/ClassesCt.lean` and `PuleoMultithreshold/BoundednessOQ4.lean`.
-/

namespace PuleoMultithreshold

/-- Section 1 (Jamison–Sprague 2020; Puleo 2020): `(θ₁, ..., θₖ)`-threshold representation. -/
def IsMultithresholdRep {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (G : SimpleGraph V)
    (r : V → ℝ) : Prop :=
  ∀ v w : V, v ≠ w →
    (G.Adj v w ↔ Odd ((Finset.univ.filter fun i : Fin k ↦ θ i ≤ r v + r w).card))

def IsMultithresholdWith {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (G : SimpleGraph V) : Prop :=
  StrictMono θ ∧ ∃ r : V → ℝ, IsMultithresholdRep θ G r

/-- Sections 1–2: explicit `(-1, 1, t)`-representation (`r v + r w ∈ [-1, 1) ∪ [t, ∞)`). -/
def IsMinusOneOneTRep {V : Type*} (t : ℝ) (G : SimpleGraph V) (r : V → ℝ) : Prop :=
  ∀ v w : V, v ≠ w →
    (G.Adj v w ↔ ((-1 : ℝ) ≤ r v + r w ∧ r v + r w < 1) ∨ t ≤ r v + r w)

def IsMinusOneOneTThreshold {V : Type*} (t : ℝ) (G : SimpleGraph V) : Prop :=
  ∃ r : V → ℝ, IsMinusOneOneTRep t G r

abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- The class `C_t` (`t > 1`) of finite simple `(-1, 1, t)`-threshold graphs. -/
def classCt (t : ℝ) : Set FinGraph :=
  {G : FinGraph | IsMinusOneOneTThreshold t G.2}

/-- `G` is a `k`-threshold graph (`∃ θ₁ < ⋯ < θₖ`). -/
def IsKThreshold {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ θ : Fin k → ℝ, IsMultithresholdWith θ G

/-- Threshold number `Θ(G) = min {k : ℕ | IsKThreshold G k}`. -/
noncomputable def thresholdNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKThreshold G k}

/-- Classical (`1`-)threshold graph (Chvátal–Hammer 1977). -/
def IsThresholdGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsKThreshold G 1

/-- `H` is a union (edge cover) of `m` threshold graphs on `V`. -/
def HasThresholdCover {V : Type*} (H : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ T : Fin m → SimpleGraph V, (∀ i : Fin m, IsThresholdGraph (T i)) ∧ H = ⨆ i : Fin m, T i

/-- Cozzens–Leibowitz threshold dimension `t(H)`. -/
noncomputable def thresholdDim {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | HasThresholdCover H m}

/-- Section 4, Open Question 2: "Are there uncountably many distinct classes `C_t`?" -/
def OpenQuestion2 : Prop :=
  ¬ (classCt '' Set.Ioi (1 : ℝ)).Countable

/-- Section 4, Open Question 3: "Are there distinct real numbers `t, t' > 1` with `C_t = C_{t'}`?" -/
def OpenQuestion3 : Prop :=
  ∃ t t' : ℝ, 1 < t ∧ 1 < t' ∧ t ≠ t' ∧ classCt t = classCt t'

/-- Section 4, Open Question 4: "Is `Θ(G)` bounded on the class of graphs `G` with `t(Gᶜ) = 2`?" -/
def OpenQuestion4 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), thresholdDim Gᶜ = 2 → thresholdNumber G ≤ B

end PuleoMultithreshold
