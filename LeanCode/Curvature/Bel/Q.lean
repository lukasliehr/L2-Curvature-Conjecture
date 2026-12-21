import Curvature.Bel.Q.Contraction
import Mathlib.Tactic.Module

/-!
# Bel–Robinson tensor and polarization

Definition 19.9 (`st:bel:Q-def`). The metric and orientation stay fixed
in the polarization identity. The algebra is valid on every covariant
four-tensor. A Weyl field gives the corresponding field by pointwise
application of `Q`.
-/

open Module
noncomputable section

namespace Curvature.Bel

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)

def mixed (F G : Tensor V 0 4) : Tensor V 0 4 :=
  cross L F G + cross L (leftDual L o F) (leftDual L o G)

def Q (F : Tensor V 0 4) : Tensor V 0 4 := mixed L o F F

def polar (F G : Tensor V 0 4) : Tensor V 0 4 :=
  (1/2 : ℝ) • (mixed L o F G + mixed L o G F)

theorem polar_self (F : Tensor V 0 4) : polar L o F F = Q L o F := by
  unfold polar Q
  module

theorem polar_comm (F G : Tensor V 0 4) : polar L o F G = polar L o G F := by
  unfold polar
  rw [add_comm]

theorem polar_identity (F G : Tensor V 0 4) :
    polar L o F G = (1/4 : ℝ) • (Q L o (F + G) - Q L o (F - G)) := by
  simp only [polar,Q,mixed,sub_eq_add_neg,leftDual_add,leftDual_neg,
    (cross_add L _ _ _).1,(cross_add L _ _ _).2,(cross_neg L _ _).1,(cross_neg L _ _).2]
  module

theorem Q_neg (F : Tensor V 0 4) : Q L o (-F) = Q L o F := by
  simp only [Q,mixed,leftDual_neg,(cross_neg L _ _).1,(cross_neg L _ _).2,neg_neg]

variable {L} {b : Basis Slot ℝ V}

theorem Q_frame (hb : Observer.LorentzFrame L.toLinearMap b 0) (F : Tensor V 0 4) :
    entries b (Q L o F) = quadratic (entries b F) (entries b (leftDual L o F)) := by
  rw [Q,mixed,entries_add,cross_frame hb,cross_frame hb]
  rfl

end Curvature.Bel
