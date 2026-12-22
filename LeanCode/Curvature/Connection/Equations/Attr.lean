import Mathlib.Tactic.Attr.Register

/-!
# Evaluation simp set

The simp set `frame_ev` evaluates identities of the frame algebra of a
setting, as in Lemma `st:connection:TA-lemma`, at a spacetime point.
-/

/-- Evaluation of elements and matrices of a frame algebra. -/
register_simp_attr frame_ev
