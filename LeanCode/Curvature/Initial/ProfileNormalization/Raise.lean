import Curvature.Initial.ProfileNormalization.Projection
import Curvature.Initial.SmoothProfile.Metric

/-!
# Raising a Cartesian weak gradient

Lemma `st:scalar-assembly:selected-packet:words`. Estimate the
complex metric length of the actual two raised real vectors, then
the square sum over both angular slots.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open StructuredSymbol (Symbol S1 S3 gradientSize mixedSize)
open CapArea (frame)
open Sobolev (classicalGradient Gradient Hs axis)
open Optical.NormalData (plus)
open AngularChain (d)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

open DiagonalCaps (Geometry)
open StructuredSymbol (raise)

namespace Metric
variable (G : Geometry) (x : Space)

def covector (f : Fin 3 → ℝ) : Space →L[ℝ] ℝ :=
  ∑ i, f i • EuclideanSpace.proj i

theorem covector_le (q : Gradient 3 ℂ) (f : Fin 3 → ℝ) (hf : ∀ i, |f i| ≤ ‖q i‖) :
    ‖covector f‖ ≤ ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have he : covector f v = ∑ i, f i * v i := by
    simp only [covector,sum_apply,smul_apply,smul_eq_mul]
    rfl
  rw [he,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,EuclideanSpace.real_norm_sq_eq,Sobolev.gradient_norm_sq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i) _

theorem musical_le (L : Space →L[ℝ] ℝ) :
    G.metric.length x ((G.metric.dot x).inverse L) ≤ 2 * ‖L‖ := by
  let v := (G.metric.dot x).inverse L
  have he : G.metric.length x v ^ 2 = L v := by
    rw [G.metric.length_sq (mem_univ x)]
    exact DFunLike.congr_fun ((G.metric.invertible (mem_univ x)).self_apply_inverse L) v
  rcases (nonneg G x v).eq_or_lt with h|h
  · exact h.symm.le.trans (by positivity)
  apply le_of_mul_le_mul_right _ h
  change G.metric.length x v * G.metric.length x v ≤ _ * G.metric.length x v
  rw [← sq,he,mul_comm (2:ℝ),mul_assoc]
  exact (le_abs_self _).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (euclidean ..) (norm_nonneg _)))

theorem raise_le (q : Gradient 3 ℂ) :
    G.metric.complexLength x (raise G.metric x q) ≤ 4 * ‖q‖ := by
  let v := raise G.metric x q
  have h₁ : G.metric.length x v.1 ≤ 2 * ‖q‖ :=
    (musical_le G x _).trans (mul_le_mul_of_nonneg_left
      (covector_le q _ fun i => Complex.abs_re_le_norm _) (by norm_num))
  have h₂ : G.metric.length x v.2 ≤ 2 * ‖q‖ :=
    (musical_le G x _).trans (mul_le_mul_of_nonneg_left
      (covector_le q _ fun i => Complex.abs_im_le_norm _) (by norm_num))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  change G.metric.dot x v.1 v.1 + G.metric.dot x v.2 v.2 ≤ _
  rw [← G.metric.length_sq (mem_univ x),← G.metric.length_sq (mem_univ x)]
  nlinarith only [pow_le_pow_left₀ (nonneg ..) h₁ 2,pow_le_pow_left₀ (nonneg ..) h₂ 2,
    sq_nonneg ‖q‖]

theorem mixed_le (q : Fin 2 → Space → Gradient 3 ℂ) :
    ‖mixedSize G.metric q x‖ ≤ 4 * (‖q 0 x‖ + ‖q 1 x‖) := by
  have h := fun i => pow_le_pow_left₀ (Real.sqrt_nonneg _) (raise_le G x (q i x)) 2
  rw [mixedSize,Real.norm_of_nonneg (Real.sqrt_nonneg _),Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (add_le_add (h 0) (h 1)).trans ?_
  nlinarith only [mul_nonneg (norm_nonneg (q 0 x)) (norm_nonneg (q 1 x))]

end Metric
end Curvature.Initial.SmoothProfile
