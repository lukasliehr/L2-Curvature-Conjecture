import Curvature.DivCurl.Notation.Geometry
import Curvature.Geometry.GlobalChart
import Curvature.Green.Energy.Chain

/-!
# Sobolev and lower volume bounds in a global chart

Part 16, `st:fd154-2:comparable-leaf`. The Sobolev bound uses the scalar comparison at
exponent six, the flat inequality and the differential comparison at exponent two. Their
powers `1/4` and `5/4` add up to `3/2`. The metric ball contains the preimage of the
Euclidean ball of radius `r/√Λ`, and the density is at least `Λ^(-3/2)`.
-/

open Filter MeasureTheory Set Module Manifold Metric
open scoped ENNReal ContDiff Manifold Real Topology
noncomputable section

namespace Curvature.GlobalChart

open MetricWeights (Comparable)
open CoordinateDensity (differentialLength)
open Sobolev (S₃ S₃_pos classicalGradient)
open Hilbert.ManifoldEnergy (SobolevBound smooth compact)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The Sobolev constant `S_Λ = S₃ Λ^(3/2)`. -/
def sobolevFactor (Λ : ℝ) : ℝ := S₃ * Λ ^ (3/2:ℝ)

/-- The volume constant `v_Λ = |B₁(0)| Λ⁻³`. -/
def volumeFactor (Λ : ℝ) : ℝ := volume.real (ball (0 : X) 1) * Λ ^ (-(3:ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (hg : IsRiemannian I g) {Λ : ℝ}

/-- For real functions the square-sum length is the operator norm of the differential. -/
theorem differentialLength_eq (u : M → ℝ) (x : M) :
    differentialLength g u x = hg.differentialNorm u x := by
  obtain ⟨b⟩ := DivCurl.frame_nonempty hg finrank_euclideanSpace_fin x
  rw [CoordinateDensity.differentialLength_frame hg b.property,
    ← Real.sqrt_sq (hg.differentialNorm_nonneg u x), DivCurl.differentialNorm_sq hg u b]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem sobolev (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hc : HasCompactSupport u) :
    eLpNorm u 6 (hg.volumeMeasure b₃) ≤ ENNReal.ofReal (sobolevFactor Λ) *
      eLpNorm (hg.differentialNorm u) 2 (hg.volumeMeasure b₃) := by
  have hp := zero_lt_one.trans_le hΛ
  have hv : ContDiff ℝ 1 (u ∘ z.symm) :=
    contMDiff_iff_contDiff.mp (hu.comp (z.symm.contMDiff.of_le (by simp)))
  have h₁ := CoordinateDensity.eLpNorm_le hg z.symm b₃ hΛ h u 6
  have h₂ := Sobolev.sobolev_three_smooth hv (hc.comp_homeomorph z.symm.toHomeomorph)
  have h₃ := CoordinateDensity.gradient_eLpNorm_le hg z.symm b₃ hΛ h
    (hu.mdifferentiable one_ne_zero) 2
  rw [show differentialLength g u = hg.differentialNorm u from
    funext (differentialLength_eq hg u)] at h₃
  refine (h₁.trans (mul_le_mul_right (h₂.trans (mul_le_mul_right h₃ _)) _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by have := S₃_pos; positivity)]
  congr 2
  rw [sobolevFactor, mul_right_comm, ← Real.rpow_add hp, mul_comm]
  norm_num

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The chart ball of radius `r/√Λ` lies in the metric ball. -/
theorem preimage_ball (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) (p : M) {r : ℝ} :
    z ⁻¹' ball (z p) (r/√Λ) ⊆ hg.spatialBall p r := by
  letI := hausdorff z
  letI := connected z
  intro q hq
  have hs : 0 < √Λ := Real.sqrt_pos.mpr (zero_lt_one.trans_le hΛ)
  rw [hg.spatialBall_connected]
  refine (dist_bounds z hg hΛ h p q).2.trans_lt ?_
  rw [norm_sub_rev, ← dist_eq_norm, ← lt_div_iff₀' hs]
  exact hq

theorem ball_volume (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) (p : M) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (volumeFactor Λ * r^3) ≤ hg.volumeMeasure b₃ (hg.spatialBall p r) := by
  have hp := zero_lt_one.trans_le hΛ
  have hs : 0 < √Λ := Real.sqrt_pos.mpr hp
  have hc := Real.rpow_pos_of_pos hp (3/2)
  let B := ball (z p) (r/√Λ)
  have hv : volume B ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) * hg.volumeMeasure b₃ (z ⁻¹' B) := by
    have hb := CoordinateDensity.volume_le (riemannian z hg).symm hΛ h B
    rw [← Measure.map_apply z.continuous.measurable measurableSet_ball, volume_map z hg]
    simpa only [Nat.cast_ofNat] using! hb
  have he : volume B = ENNReal.ofReal (Λ ^ (3/2:ℝ)) * ENNReal.ofReal (volumeFactor Λ * r^3) := by
    have hf : volume (ball (0 : X) 1) = ENNReal.ofReal (volume.real (ball (0 : X) 1)) :=
      (ofReal_measureReal measure_ball_lt_top.ne).symm
    rw [Measure.addHaar_ball volume _ (by positivity), finrank_euclideanSpace_fin, hf,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le]
    congr 1
    have hq : (√Λ)^3 = Λ ^ (3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]; norm_num
    have hn : Λ ^ (-(3:ℝ)) = (Λ ^ (3/2:ℝ))⁻¹ * (Λ ^ (3/2:ℝ))⁻¹ := by
      rw [← Real.rpow_neg hp.le, ← Real.rpow_add hp]; norm_num
    rw [volumeFactor, div_pow, hq, hn]
    field_simp
  rw [he, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
    at hv
  exact hv.trans (measure_mono (preimage_ball z hg hΛ h p))

/-- The same Sobolev inequality in the form used by the scalar energy space. -/
theorem sobolevBound [T2Space M] (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) :
    SobolevBound hg (sobolevFactor Λ) := by
  have hn : 0 ≤ sobolevFactor Λ := by
    have := S₃_pos
    have := zero_lt_one.trans_le hΛ
    unfold sobolevFactor
    positivity
  refine ⟨hn, fun t => ?_⟩
  have hl : hg.differentialNorm t.val = Green.covectorLength g (mvfderiv I t.val) :=
    funext fun x => (differentialLength_eq hg _ x).symm.trans
      (CoordinateDensity.differentialLength_real g _ x)
  have hs := sobolev z hg hΛ h ((smooth t).of_le (by simp)) (compact t)
  rw [hl] at hs
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Green.Energy.test_mem t hg).2.ne) hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn,
    funext (Green.covectorLength_eq hg (mvfderiv I t.val))] at hh
  exact hh

/-- All conclusions on a comparable leaf. The two constants depend on `Λ` only. -/
theorem comparable_leaf (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) :
    (∃ (_ : T2Space M) (_ : ConnectedSpace M), hg.LengthComplete ∧
      @CompleteSpace M hg.metric.toUniformSpace ∧ SobolevBound hg (sobolevFactor Λ)) ∧
    (∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → HasCompactSupport u →
      eLpNorm u 6 (hg.volumeMeasure b₃) ≤ ENNReal.ofReal (sobolevFactor Λ) *
        eLpNorm (hg.differentialNorm u) 2 (hg.volumeMeasure b₃)) ∧
    ∀ (p : M) (r : ℝ), 0 < r →
      ENNReal.ofReal (volumeFactor Λ * r^3) ≤ hg.volumeMeasure b₃ (hg.spatialBall p r) := by
  letI := hausdorff z
  letI := connected z
  exact ⟨⟨inferInstance, inferInstance, lengthComplete z hg hΛ h, (complete z hg hΛ h).2,
    sobolevBound z hg hΛ h⟩, fun u hu hc => sobolev z hg hΛ h (hu.of_le (by simp)) hc,
    fun p r hr => ball_volume z hg hΛ h p hr⟩

end Curvature.GlobalChart
