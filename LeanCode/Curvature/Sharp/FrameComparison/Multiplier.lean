import Curvature.Sharp.FrameComparison.Density
import Curvature.Sharp.Euclidean.Tuples

/-!
# Scalar multipliers on real list norms

The complex estimate is applied to individual coordinates.
A coordinate with infinite Sobolev norm is handled with the
positive common bound, so no finite-domain restriction remains.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.Sharp.Frame

open Sobolev (L2Class axis Gradient HasWeakGradient)
open Euclidean (realSize)

variable {s K D : ℝ} {m : X → ℝ}

/-- The scalar estimate consumed by the component argument. -/
def ScalarBound (s D : ℝ) : Prop :=
  ∀ {m : X → ℂ} {g : X → Gradient 2 ℂ}, MemLp m ⊤ volume → MemLp g 2 volume →
    HasWeakGradient ⊤ m g → ∀ {u v : L2Class 2 ℂ},
    ⇑v =ᵐ[volume] (fun x => m x * u x) →
    hSize s (𝓕 u : L2Class 2 ℂ) < ⊤ →
    hSize s (𝓕 v : L2Class 2 ℂ) ≤ ENNReal.ofReal D *
      (eLpNorm m ⊤ volume + eLpNorm g 2 volume) * hSize s (𝓕 u : L2Class 2 ℂ)

theorem scalar_multiplier (hD : 0 < D) (h : ScalarBound s D) (hK : 0 < K)
    (hs : ContDiff ℝ ∞ m) (hm : ∀ x, ‖m x‖ ≤ K)
    (hg : eLpNorm (gradient m) 2 volume ≤ ENNReal.ofReal (K^3))
    {u v : L2Class 2 ℂ} (he : ⇑v =ᵐ[volume] fun x => (m x : ℂ) * u x) :
    hSize s (𝓕 v : L2Class 2 ℂ) ≤ ENNReal.ofReal (D * (K + K^3)) *
      hSize s (𝓕 u : L2Class 2 ℂ) := by
  by_cases hu : hSize s (𝓕 u : L2Class 2 ℂ) < ⊤
  · have hb : eLpNorm (fun x => (m x : ℂ)) ⊤ volume ≤ ENNReal.ofReal K :=
      eLpNormEssSup_le_of_ae_bound (.of_forall fun x => (Complex.norm_real _).trans_le (hm x))
    have hc : eLpNorm (complexGradient m) 2 volume ≤ ENNReal.ofReal (K^3) :=
      (eLpNorm_congr_norm_ae (.of_forall (complexGradient_norm m))).trans_le hg
    have hu' := h ⟨(Complex.continuous_ofReal.comp hs.continuous).aestronglyMeasurable,
      hb.trans_lt ENNReal.ofReal_lt_top⟩
      ⟨(complexGradient_continuous hs).aestronglyMeasurable,hc.trans_lt ENNReal.ofReal_lt_top⟩
      (complexGradient_weak hs) he hu
    rw [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_add hK.le (by positivity)]
    exact hu'.trans (mul_le_mul_left (mul_le_mul_right (add_le_add hb hc) _) _)
  · rw [top_unique (not_lt.mp hu),ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_multiplier (hD : 0 < D) (h : ScalarBound s D) (hK : 0 < K)
    (hs : ContDiff ℝ ∞ m) (hm : ∀ x, ‖m x‖ ≤ K)
    (hg : eLpNorm (gradient m) 2 volume ≤ ENNReal.ofReal (K^3))
    {u v : L2Class 2 E} (he : ⇑v =ᵐ[volume] fun x => m x • u x) :
    realSize s v ≤ ENNReal.ofReal (D * (K + K^3)) * realSize s u := by
  let b := stdOrthonormalBasis ℝ E
  exact Euclidean.realSize_le b fun i =>
    scalar_multiplier hD h hK hs hm hg (Euclidean.component_smul b he i)

namespace Leaf

variable (L : Leaf K)

theorem density_multiplier (hL : L.density) (hD : 0 < D) (h : ScalarBound s D)
    (u : L2Class 2 E) :
    realSize s (multiply L.density_mem u) ≤ ENNReal.ofReal (D * (K + K^3)) * realSize s u :=
  real_multiplier hD h L.P.pos L.P.density_smooth
    (fun x => (Real.norm_of_nonneg (L.P.density_pos x).le).trans_le (L.P.density x).2)
    (L.gradient_bound hL) (multiply_ae _ _)

theorem inv_density_multiplier (hL : L.density) (hD : 0 < D) (h : ScalarBound s D)
    (u : L2Class 2 E) :
    realSize s (multiply L.inv_density_mem u) ≤ ENNReal.ofReal (D * (K + K^3)) * realSize s u :=
  real_multiplier hD h L.P.pos L.inv_density_smooth
    (fun x => (Real.norm_of_nonneg (inv_nonneg.mpr (L.P.density_pos x).le)).trans_le
      (L.inv_density_le x)) (L.inv_gradient_bound hL) (multiply_ae _ _)

end Leaf
end Curvature.Sharp.Frame
