import Curvature.Restart.WeightedTransport.Arrays

/-!
# Weighted error norms

The exterior Hessian estimate is used only to control the last
two summands of the scalar majorant. The same compact multiplier
appears in all four remainder arrays.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true

namespace Transport
variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

private theorem four_sum {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] {a : X → A} {b : X → B} {c : X → C} {q : X → ℝ} {μ : Measure X}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) (hq : AEStronglyMeasurable q μ) :
    eLpNorm (fun x => ‖a x‖ + ‖b x‖ + (‖c x‖ + q x)) 2 μ ≤
      eLpNorm a 2 μ + eLpNorm b 2 μ + (eLpNorm c 2 μ + eLpNorm q 2 μ) := by
  have hp := eLpNorm_add_le ha.norm hb.norm (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hr := eLpNorm_add_le hc.norm hq (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_norm,eLpNorm_norm] at hp
  rw [eLpNorm_norm] at hr
  exact (eLpNorm_add_le (ha.norm.add hb.norm) (hc.norm.add hq)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hp hr)

def tail (R : ℝ) (g k : X → Mat) (n m : X → ℝ) :=
  lp (exterior R) (fun x => m x * u g k x * (u g k x + v n x)) 2 +
    lp (exterior R) (fun x => m x • D 2 n x) 2

theorem error_integral (h : Slice R Λ M g k n) (hm : Multiplier R M m) :
    lp (exterior R) (fun x => m x * error g k n x) 2 ≤ Z g k m R + tail R g k n m := by
  let a := fun x => m x • D 2 g x
  let b := fun x => m x • D 1 k x
  let c := fun x => m x • D 2 n x
  let q := fun x => m x * u g k x * (u g k x + v n x)
  have hc := hm.smooth.continuousOn
  have hu : ContinuousOn (u g k) (exterior R) :=
    (D_continuous h.g_smooth 1).norm.add h.k_smooth.continuousOn.norm
  have hv : ContinuousOn (v n) (exterior R) := (D_continuous h.n_smooth 1).norm
  have ms := (exterior R).isOpen.measurableSet
  have hs := four_sum (μ := vol (exterior R)) (a := a) (b := b) (c := c) (q := q)
    ((hc.smul (D_continuous h.g_smooth 2)).aestronglyMeasurable ms)
    ((hc.smul (D_continuous h.k_smooth 1)).aestronglyMeasurable ms)
    ((hc.smul (D_continuous h.n_smooth 2)).aestronglyMeasurable ms)
    (((hc.mul hu).mul (hu.add hv)).aestronglyMeasurable ms)
  have he : (fun x => m x * error g k n x) =ᵐ[vol (exterior R)]
      fun x => ‖a x‖ + ‖b x‖ + (‖c x‖ + q x) := by
    filter_upwards [ae_restrict_mem ms] with x hx
    simp only [error,depth,a,b,c,q,norm_smul,Real.norm_of_nonneg (hm.nonneg x hx)]
    ring
  refine (eLpNorm_congr_ae he).trans_le (hs.trans ?_)
  change lp (exterior R) a 2 + lp (exterior R) b 2 +
    (lp (exterior R) c 2 + lp (exterior R) q 2) ≤ 1 + lp (exterior R) a 2 +
      lp (exterior R) b 2 + (lp (exterior R) q 2 + lp (exterior R) c 2)
  rw [add_comm (lp (exterior R) c 2)]
  exact add_le_add (add_le_add le_add_self le_rfl) le_rfl

theorem scale_integral {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : X → A}
    (h : Slice R Λ M g k n) (hm : Multiplier R M m)
    (he : ∀ x ∈ exterior R, ‖f x‖ ≤ scale Λ M * error g k n x) :
    lp (exterior R) (fun x => m x • f x) 2 ≤
      ENNReal.ofReal (scale Λ M) * (Z g k m R + tail R g k n m) := by
  refine le_trans ?_ (mul_le_mul_right (error_integral h hm) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
  filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
  let z : Sample Λ M := ⟨R,g,k,n,x,h,hx⟩
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (show 0 ≤ error g k n x from E_nonneg z),
    mul_left_comm (scale Λ M)]
  exact mul_le_mul_of_nonneg_left (he x hx) (norm_nonneg _)

end Transport

open Transport
namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht

theorem integral {m : X → ℝ} (hm : Multiplier R M m) :
    lp (exterior R) (fun x => m x • Farray (k t) (n t) x) 2 +
      lp (exterior R) (fun x => m x • Garray (g t) (k t) (n t) x) 2 +
      lp (exterior R) (fun x => m x • Varray (g t) (n t) x) 2 +
      lp (exterior R) (fun x => m x • 𝒟array (g t) (k t) x) 2 ≤
      4 * ENNReal.ofReal (scale Λ M) * (Z (g t) (k t) m R + tail R (g t) (k t) (n t) m) := by
  have hs := h.slice t ht
  let B := ENNReal.ofReal (scale Λ M) * (Z (g t) (k t) m R + tail R (g t) (k t) (n t) m)
  rw [mul_assoc,show 4 * B = B+B+B+B by ring]
  refine add_le_add (add_le_add (add_le_add (scale_integral hs hm ?_)
    (scale_integral hs hm ?_)) (scale_integral hs hm ?_)) (scale_integral hs hm ?_)
  all_goals
    intro x hx
    refine le_trans ?_ (h.error_le ht hx)
    linarith only [norm_nonneg (Farray (k t) (n t) x),norm_nonneg (Garray (g t) (k t) (n t) x),
      norm_nonneg (Varray (g t) (n t) x),norm_nonneg (𝒟array (g t) (k t) x)]

end Evolution
end Curvature.Restart.Exterior
