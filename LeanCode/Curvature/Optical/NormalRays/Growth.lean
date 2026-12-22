import Curvature.Optical.NormalRays.Basic
import Curvature.Optical.NormalRays.Symbol

/-!
# Two-sided growth of the ray momentum

In `st:fd031-1:ray-existence` use the squared norm, so the estimate
is valid even before excluding zero from a cutoff trajectory. This
one calculation gives the exact radii for either sign of the symbol.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical

namespace NormalBounds

variable (B : NormalBounds)

def rMinus := B.c₀ * Real.exp (-(B.κ * B.L))
def rPlus := B.C₀ * Real.exp (B.κ * B.L)

theorem rMinus_pos : 0 < B.rMinus := mul_pos B.initial_pos (Real.exp_pos _)
theorem rPlus_pos : 0 < B.rPlus :=
  mul_pos (B.initial_pos.trans_le B.initial_ordered) (Real.exp_pos _)

end NormalBounds

namespace NormalData

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem growth {L κ : ℝ} {P V : ℝ → Space}
    (hd : ∀ t ∈ Icc 0 L, HasDerivWithinAt P (V t) (Icc 0 L) t)
    (hv : ∀ t ∈ Icc 0 L, ‖V t‖ ≤ κ * ‖P t‖) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ‖P 0‖ * Real.exp (-(κ*t)) ≤ ‖P t‖ ∧ ‖P t‖ ≤ ‖P 0‖ * Real.exp (κ*t) := by
  let F (k r : ℝ) := Real.exp (k*r) * ‖P r‖^2
  let G (k r : ℝ) := Real.exp (k*r) * (k*‖P r‖^2 + 2*⟪P r,V r⟫)
  have hg (k r : ℝ) (hr : r ∈ Icc 0 L) : HasDerivWithinAt (F k) (G k r) (Icc 0 L) r := by
    have he := ((hasDerivAt_id' r).const_mul k).exp
    refine (he.hasDerivWithinAt.mul (hd r hr).norm_sq).congr_deriv ?_
    unfold G
    ring
  have hb (r : ℝ) (hr : r ∈ Icc 0 L) : |⟪P r,V r⟫| ≤ κ * ‖P r‖^2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hv r hr)
      (norm_nonneg _)).trans_eq (by ring))
  have hi : MonotoneOn (F (2*κ)) (Icc 0 L) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G (2*κ)) (convex_Icc _ _)
      (fun r hr => (hg _ r hr).continuousWithinAt)
      (fun r hr => (hg _ r (interior_subset hr)).mono interior_subset) fun r hr => ?_
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [(abs_le.mp (hb r (interior_subset hr))).1])
  have ha : AntitoneOn (F (-(2*κ))) (Icc 0 L) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := G (-(2*κ))) (convex_Icc _ _)
      (fun r hr => (hg _ r hr).continuousWithinAt)
      (fun r hr => (hg _ r (interior_subset hr)).mono interior_subset) fun r hr => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith only [(abs_le.mp (hb r (interior_subset hr))).2])
  have h₀ : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h₁ := hi h₀ ht ht.1
  have h₂ := ha h₀ ht ht.1
  have he (r : ℝ) : Real.exp (2*r) = Real.exp r ^ 2 := by rw [two_mul,Real.exp_add,sq]
  simp only [F,mul_zero,Real.exp_zero,one_mul,mul_assoc,neg_mul,Real.exp_neg,he] at h₁ h₂
  rw [inv_mul_le_iff₀ (sq_pos_of_pos (Real.exp_pos _))] at h₂
  constructor
  · rw [Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),mul_comm ‖P t‖]
    exact le_of_sq_le_sq (by rw [mul_pow]; exact h₁) (by positivity)
  rw [mul_comm ‖P 0‖]
  exact le_of_sq_le_sq (by rw [mul_pow]; exact h₂) (by positivity)

variable {B : NormalBounds} {D : NormalData B} {σ : Sign}

theorem momentum_bounds {P V : ℝ → Space}
    (hd : ∀ t ∈ Icc 0 B.L, HasDerivWithinAt P (V t) (Icc 0 B.L) t)
    (hv : ∀ t ∈ Icc 0 B.L, ‖V t‖ ≤ B.κ * ‖P t‖)
    (h₀ : ‖P 0‖ ∈ Icc B.c₀ B.C₀) {t : ℝ} (ht : t ∈ Icc 0 B.L) :
    ‖P t‖ ∈ Icc B.rMinus B.rPlus := by
  have hh := growth hd hv ht
  have he := mul_le_mul_of_nonneg_left ht.2 B.κ_nonneg
  exact ⟨(mul_le_mul h₀.1 (Real.exp_le_exp.mpr (neg_le_neg he))
    (Real.exp_pos _).le (norm_nonneg _)).trans hh.1,
    hh.2.trans (mul_le_mul h₀.2 (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
      (B.initial_pos.le.trans B.initial_ordered))⟩

theorem Rays.bounds (R : D.Rays σ) {t : ℝ} (ht : t ∈ Icc 0 B.L) (y : Space) (w : Sphere) :
    ‖R.P (t,y,w)‖ ∈ Icc B.rMinus B.rPlus := by
  refine momentum_bounds (P := fun r => R.P (r,y,w))
    (V := fun r => D.Hx σ r (R.F (r,y,w)) (R.P (r,y,w)))
    (fun r hr => R.momentum r hr y w) (fun r hr => D.Hx_bound σ hr _ (R.nonzero r hr y w)) ?_ ht
  rw [R.initialP]
  exact D.initialMomentum_bound σ y w

end NormalData
end Curvature.Optical
