import Curvature.Harmonic.MetricChange.Calculus
import Curvature.Weighted.MatrixInverse

/-!
# Directional bounds for a matrix field and its inverse

In `st:fd019-3:metric-change`, three inverse images of unit basis
vectors enter the first derivative calculation, and pairs of these
vectors enter the second derivative calculation. The bounds below
hold on the entire ball of directions of norm at most K.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {f g : X → Mat 3} {x : X} {U : Set X} {K a b c d e k : ℝ}

/-- The last two bounds hold for every direction of norm at most K. -/
structure Bounds (f : X → Mat 3) (x : X) (K a b c : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  value : ‖f x‖ ≤ a
  grad : ∀ v, ‖v‖ ≤ K → ‖fderiv ℝ f x v‖ ≤ b
  hess : ∀ v w, ‖v‖ ≤ K → ‖w‖ ≤ K → ‖H f x v w‖ ≤ c

theorem second_apply_bound (f : X → Mat 3) (x v w : X) :
    ‖H f x v w‖ ≤ ‖D₂ f x‖ * ‖v‖ * ‖w‖ := by
  have he : H f x v w = ∑ i, v i • H f x (Sobolev.axis i) w := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v, map_sum]
    simp only [map_smul, sum_apply, smul_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖v i‖ * (‖D₂ f x i‖ * ‖w‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_first (H f x (Sobolev.axis i)) w)
        (norm_nonneg _)
    _ ≤ _ := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
      rw [← Sobolev.gradient_norm_sq v, ← Sobolev.gradient_norm_sq (D₂ f x),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]

theorem Bounds.of_arrays (hf : ContDiffAt ℝ ∞ f x) (hK : 0 ≤ K) (ha : ‖f x‖ ≤ a) :
    Bounds f x K a (‖D₁ f x‖ * K) (‖D₂ f x‖ * K * K) := by
  refine ⟨hf, ha, fun v hv => ?_, fun v w hv hw => ?_⟩
  · exact (norm_apply_le_first _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  · exact (second_apply_bound f x v w).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hw (norm_nonneg _) (by positivity))

theorem Bounds.transposed (hf : Bounds f x K a b c) :
    Bounds (fun y => (f y)ᵀ) x K a b c := by
  refine ⟨transpose.contDiff.contDiffAt.comp x hf.smooth, ?_, fun v hv => ?_, fun v w hv hw => ?_⟩
  · rw [frobenius_transpose]; exact hf.value
  · rw [fderiv_transpose hf.smooth, frobenius_transpose]; exact hf.grad v hv
  · rw [second_transpose hf.smooth, frobenius_transpose]; exact hf.hess v w hv hw

private theorem product_le {A B : Mat 3} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a*b :=
  (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem sum_le {A B : Mat 3} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A + B‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add ha hb)

theorem Bounds.mul (hf : Bounds f x K a b c) (hg : Bounds g x K d e k) :
    Bounds (fun y => f y * g y) x K (a*d) (b*d + a*e) (c*d + b*e + b*e + a*k) := by
  refine ⟨hf.smooth.mul hg.smooth, product_le hf.value hg.value, fun v hv => ?_,
    fun v w hv hw => ?_⟩
  · rw [fderiv_mul hf.smooth hg.smooth]
    exact sum_le (product_le (hf.grad v hv) hg.value) (product_le hf.value (hg.grad v hv))
  · rw [second_mul hf.smooth hg.smooth]
    exact sum_le (sum_le (sum_le (product_le (hf.hess v w hv hw) hg.value)
      (product_le (hf.grad w hw) (hg.grad v hv))) (product_le (hf.grad v hv) (hg.grad w hw)))
      (product_le hf.value (hg.hess v w hv hw))

/-- Differentiate the inverse rule first in direction w, then in direction v.
Only the values and the first derivatives of the inverse enter the result. -/
theorem Bounds.inv (hf : Bounds f x K a b c) (ho : IsOpen U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ f U) (hi : ∀ y ∈ U, (f y).det ≠ 0) (hd : ‖(f x)⁻¹‖ ≤ d) :
    Bounds (fun y => (f y)⁻¹) x K d (d*b*d) ((d*b*d*b + d*c)*d + d*b*(d*b*d)) := by
  let A := fun y => (f y)⁻¹
  obtain ⟨hsA,hA⟩ := Weighted.matrix_inverse ho (by simp) hs hi
  have ha : ContDiffAt ℝ ∞ A x := hsA.contDiffAt (ho.mem_nhds hx)
  have h₁ (v : X) (hv : ‖v‖ ≤ K) : ‖fderiv ℝ A x v‖ ≤ d*b*d := by
    rw [show A = _ from rfl, hA _ hx]
    exact product_le (product_le (by simpa using hd : ‖-(f x)⁻¹‖ ≤ d) (hf.grad v hv)) hd
  refine ⟨ha, hd, h₁, fun v w hv hw => ?_⟩
  let F := fun y => fderiv ℝ f y w
  have hsF : ContDiffAt ℝ ∞ F x :=
    (hf.smooth.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hsAF : ContDiffAt ℝ ∞ (fun y => A y * F y) x := ha.mul hsF
  have he : (fun y => fderiv ℝ A y w) =ᶠ[𝓝 x] fun y => -(A y * F y * A y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simpa only [A, F, neg_mul] using hA y hy w
  change ‖H A x v w‖ ≤ _
  erw [← H_apply ha, he.fderiv_eq (𝕜 := ℝ), fderiv_fun_neg, neg_apply, norm_neg,
    fderiv_mul hsAF ha, fderiv_mul ha hsF]
  have hF : ‖fderiv ℝ F x v‖ ≤ c := by
    unfold F
    erw [H_apply hf.smooth]
    exact hf.hess v w hv hw
  exact sum_le (product_le (sum_le (product_le (h₁ v hv) (hf.grad w hw))
    (product_le hd hF)) hd) (product_le (product_le hd (hf.grad w hw)) (h₁ v hv))

end Curvature.Harmonic.MetricChange
