module

public import PuleoMultithreshold.Statement
public import PuleoMultithreshold.ClassesCt
public import PuleoMultithreshold.BoundednessOQ4

/-!
# Solution: Open Questions 2, 3, and 4 on Multithreshold Graphs (Puleo 2020)

Supplies the proofs of all six declarations in `Challenge.lean` (`comparator.json`):
- `PuleoMultithreshold.thresholdNumber_spec` (re-exported from `BoundednessOQ4`)
- `PuleoMultithreshold.thresholdDim_spec` (re-exported from `BoundednessOQ4`)
- `PuleoMultithreshold.classCt_ne_of_ne`
- `PuleoMultithreshold.puleo_open_question_3_false`
- `PuleoMultithreshold.puleo_open_question_2_true`
- `PuleoMultithreshold.puleo_open_question_4_false` (re-exported from `BoundednessOQ4`)
-/

@[expose] public section

namespace PuleoMultithreshold

/-- On `t > 1`, `ClassesCt.classCt t` (defined via `[-1, 1) ∪ [t, ∞)`) coincides with
`PuleoMultithreshold.classCt t` (defined directly via `IsMultithresholdWith ![-1, 1, t]`). -/
theorem classesCt_eq_classCt {t : ℝ} (ht : 1 < t) :
    ClassesCt.classCt t = classCt t := by
  ext G
  exact ClassesCt.isMinusOneOneTThreshold_iff_multithreshold ht G.2

/-- Pairwise distinctness of the `(-1, 1, t)`-threshold classes `C_t` for all `t, t' > 1` with
`t ≠ t'`. -/
theorem classCt_ne_of_ne {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (hne : t ≠ t') :
    classCt t ≠ classCt t' := by
  rw [← classesCt_eq_classCt ht, ← classesCt_eq_classCt ht']
  intro heq
  exact hne (ClassesCt.injOn_classCt_of_sep_below_three ClassesCt.sep_below_three ht ht' heq)

/-- Negative resolution of Puleo (2020), Section 4, Open Question 3: no two distinct real numbers
`t, t' > 1` satisfy `C_t = C_{t'}`. -/
theorem puleo_open_question_3_false : ¬ OpenQuestion3 := by
  rintro ⟨t, t', ht, ht', hne, heq⟩
  exact classCt_ne_of_ne ht ht' hne heq

/-- Affirmative resolution of Puleo (2020), Section 4, Open Question 2: the family
`{C_t : t > 1}` of `(-1, 1, t)`-threshold graph classes is uncountable. -/
theorem puleo_open_question_2_true : OpenQuestion2 := by
  have heq : Set.EqOn ClassesCt.classCt classCt (Set.Ioi (1 : ℝ)) :=
    fun _ ht ↦ classesCt_eq_classCt ht
  change ¬ (classCt '' Set.Ioi (1 : ℝ)).Countable
  rw [← heq.image_eq]
  exact ClassesCt.puleo_open_question_2_true

end PuleoMultithreshold
