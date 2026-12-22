import Curvature.Optical.ParallelFrame.Covariant.Envelope

/-!
# Quadratic and fourth-power mixed norms of the rotation

For `st:fd096-1:frame-covariant` every plane inequality is on
coordinate measure. The only area conversion left is the initial
frame derivative. The same constant controls both exponents.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open ParallelFrame (growth rayCost cap_norm)
open RaySup (maximum maximum_measurable xt_eq)

namespace ParallelFrame

def covariantCost (K₀ Λ : ℝ) := growth Λ * ((Λ + (rayCost Λ + rayCost Λ)) * K₀)

theorem covariantCost_pos {K₀ Λ : ℝ} (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    0 < covariantCost K₀ Λ := by
  have := growth_pos hΛ
  have := rayCost_pos hΛ
  unfold covariantCost
  positivity

end ParallelFrame

namespace BroadFace

open ParallelFrame (covariantCost covariantCost_pos)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {p : ℝ≥0∞}

theorem initialLength_bound (hp : p = 2 ∨ p = 4) :
    eLpNorm H.initialLength p volume ≤ ENNReal.ofReal (Λ * (K₀*η)) := by
  unfold initialLength
  rw [eLpNorm_enorm]
  simp only [H.derivative_zero]
  apply cap_norm (H.P 0) _ hp
  rcases hp with rfl | rfl
  · exact le_self_add.trans (le_add_self.trans H.initial_bound)
  exact le_add_self.trans (le_add_self.trans H.initial_bound)

theorem majorant_bound (hp : p = 2 ∨ p = 4) :
    eLpNorm H.majorant p volume ≤ ENNReal.ofReal ((Λ + (rayCost Λ + rayCost Λ)) * (K₀*η)) := by
  have h₁ : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hζ := H.one_continuous H.smooth_zeta
  have hκ := H.one_continuous H.smooth_kappaBar
  have hζ' := (maximum_measurable H.time.1 hζ).aestronglyMeasurable (μ := volume)
  have hκ' := (maximum_measurable H.time.1 hκ).aestronglyMeasurable (μ := volume)
  have h := H.zeta_max hp
  have k := H.kappaBar_max hp
  rw [xt_eq H.time.1 hζ] at h
  rw [xt_eq H.time.1 hκ] at k
  have he : H.majorant = H.initialLength +
      (maximum s (H.length H.zeta) + maximum s (H.length H.kappaBar)) := rfl
  rw [he]
  refine (eLpNorm_add_le H.initialLength_measurable.aestronglyMeasurable
    (hζ'.add hκ') h₁).trans ((add_le_add (H.initialLength_bound hp)
      ((eLpNorm_add_le hζ' hκ' h₁).trans (add_le_add h k))).trans_eq ?_)
  have := H.one_le
  have := H.one_le_K₀
  have := H.size.1
  have := ParallelFrame.rayCost_pos H.one_le
  rw [add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

theorem frame_max (hR : H.RotationLaw) (hp : p = 2 ∨ p = 4) :
    xt s p ⊤ H.frameDerivative ≤ ENNReal.ofReal (covariantCost K₀ Λ * η) := by
  rw [xt_eq H.time.1 H.frameDerivative_continuous,covariantCost,mul_assoc,mul_assoc,
    ENNReal.ofReal_mul (ParallelFrame.growth_pos H.one_le).le]
  refine le_trans ?_ (mul_le_mul_right (H.majorant_bound hp) _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ H.majorant_measurable.aestronglyMeasurable
  exact .of_forall fun x => by
    rw [enorm_eq_self,enorm_eq_self]
    exact H.derivative_maximum hR x

theorem rotation_max (hR : H.RotationLaw) (hp : p = 2 ∨ p = 4) :
    xt s p ⊤ (H.length H.rotationForm) ≤ ENNReal.ofReal (covariantCost K₀ Λ * η) := by
  refine le_trans ?_ (H.frame_max hR hp)
  rw [xt_eq H.time.1 H.frameDerivative_continuous,xt_eq H.time.1 H.rotation_length_continuous]
  exact eLpNorm_mono_enorm fun x => by
    rw [enorm_eq_self,enorm_eq_self]
    exact H.rotation_maximum x

theorem covariant_bound (hR : H.RotationLaw) :
    (xt s 2 ⊤ H.frameDerivative + xt s 4 ⊤ H.frameDerivative) +
      (xt s 2 ⊤ (H.length H.rotationForm) + xt s 4 ⊤ (H.length H.rotationForm)) ≤
      ENNReal.ofReal ((4 * covariantCost K₀ Λ) * η) := by
  refine (add_le_add (add_le_add (H.frame_max hR (Or.inl rfl)) (H.frame_max hR (Or.inr rfl)))
    (add_le_add (H.rotation_max hR (Or.inl rfl)) (H.rotation_max hR (Or.inr rfl)))).trans_eq ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  ring

end BroadFace
end Curvature.Optical
