import Curvature.Parabolic.Continuation.GN.Estimate
import Curvature.Parabolic.Continuation.GN.Calculus
import Curvature.Parabolic.Continuation.Threshold
import Curvature.Sequence.LogConvex

/-!
# Interpolation for the smooth plane slope

Lemma 21.2 (`sc:paracont:gn`). Ordered derivatives take values in
Euclidean arrays. The reciprocal convention for the Lᵖ exponents
handles the undifferentiated endpoint even when the slope vanishes.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.GN
open Graph (Plane)
open Ordered (D size)
open Threshold (K C K_one)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {m i j : ℕ} {f : Plane → Plane} {e : ℝ}

/-- The boundedness and square-integrability assumptions, using the
Euclidean length of the entire array at each order. -/
def Regular (m : ℕ) (f : Plane → Plane) : Prop :=
  ∀ i ≤ m, MemLp (size i f) 2 volume ∧ ∃ c : ℝ, ∀ x, size i f x ≤ c

theorem finite (hf : ContDiff ℝ ∞ f) (hm : 1 ≤ m) (ha : Regular m f) (hi : i ≤ m) :
    MemLp (size i f) (exponent m i) volume := by
  obtain ⟨hl,_,hb⟩ := ha i hi
  exact mem_exponent (Ordered.smooth hf i).continuous.norm (fun _ => norm_nonneg _)
    hl hb hm hi

private theorem adjacent (hf : ContDiff ℝ ∞ f) (hm : 1 ≤ m) (ha : Regular m f)
    (hi : i+2 ≤ m) :
    lpNorm (size (i+1) f) (exponent m (i+1)) volume ^ 2 ≤
      K m * lpNorm (size i f) (exponent m i) volume *
        lpNorm (size (i+2) f) (exponent m (i+2)) volume := by
  let p := 2*(m:ℝ)/(i+1)
  have hi' : (i:ℝ)+2 ≤ m := by exact_mod_cast hi
  have hp : 2 < p := (lt_div_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith)
  have hp' : p ≤ 2*m := div_le_self (by positivity) (by simp)
  have hk : Real.sqrt 2 * (p-1) ≤ K m :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hp' _) (by positivity)
  have he : exponent m (i+1) = ENNReal.ofReal p := by
    rw [exponent_pos hm (by omega)]
    simp [p]
  have hw := finite hf hm ha (show i+1 ≤ m by omega)
  rw [he] at hw ⊢
  obtain ⟨hw₂,_,hb⟩ := ha (i+1) (by omega)
  obtain ⟨Y,hY,h₁,h₂⟩ := divergence (Ordered.smooth hf i) hp
  simp only [Ordered.twice hf, Ordered.next hf] at h₁ h₂
  have hi₀ := flux_integral (ha i (by omega)).1 (ha (i+2) hi).1 hw₂ hw
    (Ordered.smooth hf _).continuous.norm (fun _ => norm_nonneg _) hb hp hY h₁ h₂
  exact (adjacent_norm (finite hf hm ha (by omega : i ≤ m)) (finite hf hm ha hi)
    hw (fun _ => norm_nonneg _) hp (exponent_reciprocal hi) hi₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk lpNorm_nonneg) lpNorm_nonneg)

/-- The exact endpoint norms, for all orders including zero and m. -/
theorem interpolation (hf : ContDiff ℝ ∞ f) (hm : 1 ≤ m) (ha : Regular m f)
    (hj : j ≤ m) :
    MemLp (size j f) (exponent m j) volume ∧
    lpNorm (size j f) (exponent m j) volume ≤
      C m * lpNorm f ⊤ volume ^ (1-(j:ℝ)/m) *
        lpNorm (size m f) 2 volume ^ ((j:ℝ)/m) := by
  let a (i : ℕ) := lpNorm (size i f) (exponent m i) volume
  have hn (i : ℕ) (_ : i ≤ m) : 0 ≤ a i := lpNorm_nonneg
  have hl := Sequence.log_convex hm (K_one hm) hn (fun _ => adjacent hf hm ha) hj
  have hK : K m ^ ((j:ℝ)*(m-j)/2) ≤ C m :=
    Real.rpow_le_rpow_of_exponent_le (K_one hm) (by nlinarith [sq_nonneg ((m:ℝ)-2*j)])
  have hz : a 0 = lpNorm f ⊤ volume := by
    unfold a
    rw [exponent_zero,funext (Ordered.size_zero f),lpNorm_norm hf.continuous.aestronglyMeasurable]
  have he : a m = lpNorm (size m f) 2 volume := by unfold a; rw [exponent_end hm]
  rw [hz,he] at hl
  exact ⟨finite hf hm ha hj,hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg lpNorm_nonneg _))
    (Real.rpow_nonneg lpNorm_nonneg _))⟩

/-- Positive orders, with a prescribed pointwise upper bound for
the slope, as used in the ordered product estimate. -/
theorem interpolate (hf : ContDiff ℝ ∞ f) (hm : 1 ≤ m) (ha : Regular m f)
    (hb : ∀ x, ‖f x‖ ≤ e) (hj : 0 < j) (hjm : j ≤ m) :
    MemLp (size j f) (ENNReal.ofReal (2*(m:ℝ)/j)) volume ∧
    lpNorm (size j f) (ENNReal.ofReal (2*(m:ℝ)/j)) volume ≤
      C m * e ^ (1-(j:ℝ)/m) * lpNorm (size m f) 2 volume ^ ((j:ℝ)/m) := by
  have he : 0 ≤ e := (norm_nonneg _).trans (hb 0)
  have h : lpNorm f ⊤ volume ≤ e := by
    rw [← toReal_eLpNorm hf.continuous.aestronglyMeasurable,eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (.of_forall hb))).trans_eq (ENNReal.toReal_ofReal he)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv : 0 ≤ 1 - (j:ℝ)/m :=
    sub_nonneg.mpr ((div_le_one hm').mpr (by exact_mod_cast hjm))
  obtain ⟨hw,hl⟩ := interpolation hf hm ha hjm
  rw [exponent_pos hm hj] at hw hl
  exact ⟨hw,hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lpNorm_nonneg h hv)
      (zero_le_one.trans (Threshold.C_one hm))) (Real.rpow_nonneg lpNorm_nonneg _))⟩

end Curvature.Parabolic.Continuation.GN
