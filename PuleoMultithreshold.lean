import PuleoMultithreshold.Statement
import PuleoMultithreshold.ClassesCt
import PuleoMultithreshold.BoundednessOQ4

-- Exact definitional verification against the concise `PuleoMultithreshold/Statement.lean`
theorem puleo_open_question_3_false' : ¬ PuleoMultithreshold.OpenQuestion3 :=
  PuleoMultithreshold.ClassesCt.puleo_open_question_3_false

theorem puleo_open_question_2_true' : PuleoMultithreshold.OpenQuestion2 :=
  PuleoMultithreshold.ClassesCt.puleo_open_question_2_true

theorem puleo_open_question_4_false' : ¬ PuleoMultithreshold.OpenQuestion4 :=
  PuleoMultithreshold.puleo_open_question_4_false

#print axioms puleo_open_question_3_false'
#print axioms puleo_open_question_2_true'
#print axioms puleo_open_question_4_false'
