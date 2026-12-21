import Curvature.Parabolic.Continuation.GraphEquation.Rewrite
import Curvature.Parabolic.Graph.CoefficientMap.Exterior

/-!
# Smooth graph coefficients and the Euclidean exterior

Lemma 21.7(b),(c) (`st:paracont-b:graph-equation`). The ordered variables are exactly the six
coordinates of the ambient jet substitution. The outer formula
depends only on the two slopes, including at slope zero.
-/

open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Field)
set_option synthInstance.maxSize 512

open scoped Real RealInnerProductSpace
open Graph.Coefficient (Source position direction coeff J square)

def pack (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) : Source :=
  (s,y,WithLp.toLp 2 (Fin.cons ρ p.ofLp))

def coefficients (g k : Field) (w : Source) :=
  (A₀ g w.1 w.2.1 (w.2.2 0) (direction w),
    lower g k w.1 w.2.1 (w.2.2 0) (direction w))

def outputs : Graph.Coefficient.Output →L[ℝ] (RicciCoordinates.Mat 2 × ℝ) :=
  ((selfAdjoint.submodule ℝ (RicciCoordinates.Mat 2)).subtypeL.comp
    (WithLp.fstL 1 ℝ _ _)).prod (WithLp.sndL 1 ℝ _ _)

def outerMatrix (p : Plane) : RicciCoordinates.Mat 2 := 1 - (1+‖p‖^2)⁻¹ • square p
def outerSource (p : Plane) := √(1+‖p‖^2) - 1

theorem packed_point (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :
    position (pack s y ρ p) = Graph.point y (s+ρ) := rfl

theorem packed_slope (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :
    direction (pack s y ρ p) = p := by
  apply PiLp.ext
  intro i
  rw [Graph.Coefficient.direction_apply]
  change Fin.cons (α := fun _ => ℝ) ρ p.ofLp i.succ = _
  rw [Fin.cons_succ]

theorem packed_coefficients (g k : Field) (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :
    coefficients g k (pack s y ρ p) = (A₀ g s y ρ p,lower g k s y ρ p) := by
  rw [coefficients,packed_slope]
  rfl

theorem rationalize (p : Plane) : outerSource p = ⟪(√(1+‖p‖^2)+1)⁻¹ • p,p⟫ := by
  rw [outerSource,real_inner_smul_left,real_inner_self_eq_norm_sq,
    eq_inv_mul_iff_mul_eq₀ (by positivity)]
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+‖p‖^2)]

variable {R lo hi : ℝ} {g k : Field}

theorem coefficients_eq (h : Data R lo hi g k) (w : Source) :
    coefficients g k w = ((coeff (J g k w)).fst.val,(coeff (J g k w)).snd) := by
  obtain ⟨he,hb⟩ := Graph.Coefficient.substitution h.toData w
  rw [he,hb]
  rfl

theorem coefficients_smooth (h : Data R lo hi g k) : ContDiff ℝ ∞ (coefficients g k) := by
  rw [funext (coefficients_eq h)]
  exact outputs.contDiff.comp (Graph.Coefficient.composition_smooth h.toData)

theorem exterior (h : Data R lo hi g k) {s ρ : ℝ} {y : Plane} (p : Plane)
    (hx : R < ‖Graph.point y (s+ρ)‖) :
    A g s y ρ p = outerMatrix p ∧ lower g k s y ρ p = outerSource p := by
  have he := Graph.Coefficient.exterior h.toData (w := pack s y ρ p)
    (by rwa [packed_point])
  have ha := coefficients_eq h (pack s y ρ p)
  rw [packed_coefficients,he.1,he.2,packed_slope] at ha
  have h₁ := congrArg Prod.fst ha
  have h₂ := congrArg Prod.snd ha
  change A g s y ρ p - 1 = -((1+‖p‖^2)⁻¹ • square p) at h₁
  refine ⟨?_,h₂⟩
  rw [outerMatrix,sub_eq_iff_eq_add.mp h₁,add_comm,sub_eq_add_neg]

theorem exterior_horizontal (h : Data R lo hi g k) (s : ℝ) {y : Plane} (ρ : ℝ)
    (p : Plane) (hy : R < ‖y‖) :
    A g s y ρ p = outerMatrix p ∧ lower g k s y ρ p = outerSource p := by
  refine exterior h p (hy.trans_le (le_of_sq_le_sq ?_ (norm_nonneg _)))
  rw [Graph.point_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Curvature.Parabolic.Continuation
