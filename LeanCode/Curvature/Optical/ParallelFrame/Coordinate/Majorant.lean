import Curvature.Optical.ParallelFrame.Coordinate.Matrices
import Curvature.Optical.ParallelFrame.Coordinate.Regular
import Curvature.Optical.ParallelFrame.Covariant.Bound

/-!
# An integrable bound at each label of the chart

In `st:fd096-1:frame-coordinate` the bulk derivative bound comes
from the product rule for the weighted null form, together with the
time derivative of χ. The integral of the resulting length on a
ray belongs to L² of the label plane.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open ParallelFrame (cap_norm)

namespace ParallelFrame

theorem integral_two {s : ℝ} (hs : s ∈ Ioc 0 1) {f : ℝ × X → ℝ}
    (hf : ContinuousOn f (strip s)) :
    eLpNorm (fun x => ∫ t, f (t,x) ∂time s) 2 volume ≤ eLpNorm f 2 (slab s) := by
  rw [← Sharp.xt_two (RaySup.measurable hf)]
  apply eLpNorm_mono_enorm
  intro x
  rw [enorm_eq_self]
  have hc : AEStronglyMeasurable (fun t => f (t,x)) (time s) :=
    (on_ray hf x).aestronglyMeasurable measurableSet_Icc
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hc
  rw [eLpNorm_one_eq_lintegral_enorm,Sharp.time_mass] at hh
  have ht : ENNReal.ofReal s ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hs.2
  exact (enorm_integral_le_lintegral_enorm _).trans
    (hh.trans (mul_le_of_le_one_right zero_le (ENNReal.rpow_le_one ht (by norm_num))))

def weightCost (K₀ Λ : ℝ) := Λ+K₀+1
def majorantCost (K₀ Λ : ℝ) := 1+Λ+Λ+weightCost K₀ Λ

end ParallelFrame

namespace BroadFace

open ParallelFrame (weightCost majorantCost)
open RaySup (measurable)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X

def weight (z : ℝ × X) :=
  Λ * H.length (H.gradient H.χ) z +
    H.length (Chart.dP H.n) z * H.length H.χ z + H.length (H.Dt H.χ) z

def coordinateMajorant (x : X) :=
  ‖H.initialGradient x‖ + H.length H.χ (0,x) + H.frameDerivative (0,x) +
    ∫ t, H.weight (t,x) ∂time s

theorem weight_nonneg (z : ℝ × X) : 0 ≤ H.weight z :=
  add_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans H.one_le) (H.length_nonneg _ _))
    (mul_nonneg (H.length_nonneg _ _) (H.length_nonneg _ _))) (H.length_nonneg _ _)

theorem weight_continuous : ContinuousOn H.weight D :=
  ((H.gradient_χ_continuous.const_mul _).add
    (H.dP_continuous.mul H.χ_continuous)).add H.Dt_χ_continuous

theorem weight_bound :
    eLpNorm H.weight 2 (slab s) ≤ ENNReal.ofReal (weightCost K₀ Λ * (K₀*η)) := by
  have hΛ := H.one_le
  have hK := H.one_le_K₀
  have hη := H.size.1
  have ho : H.ordinary H.χ ≤ ENNReal.ofReal (K₀*η) :=
    le_self_add.trans (le_self_add.trans H.ordinary_bound)
  have he : H.E₁ H.χ ≤ ENNReal.ofReal (K₀*η) := le_self_add.trans (le_self_add.trans ho)
  have ht : H.bulk (H.Dt H.χ) ≤ ENNReal.ofReal (K₀*η) := le_self_add.trans (le_self_add.trans he)
  have hg : H.bulk (H.gradient H.χ) ≤ ENNReal.ofReal (K₀*η) :=
    le_add_self.trans (le_self_add.trans he)
  have hf : H.bulk H.χ ≤ ENNReal.ofReal (K₀*η) := le_add_self.trans he
  have hn : eLpNorm (H.length (Chart.dP H.n) * H.length H.χ) 2 (slab s) ≤
      ENNReal.ofReal K₀ * ENNReal.ofReal (K₀*η) := by
    refine le_trans ?_ (mul_le_mul_right hf _)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    filter_upwards [enorm_ae_le_eLpNormEssSup (H.length (Chart.dP H.n)) (slab s)] with z hz
    have hh := ENNReal.toReal_le_of_le_ofReal (by positivity) (hz.trans H.lapse_bound)
    rw [toReal_enorm] at hh
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hh.trans
      (mul_le_of_le_one_right (zero_le_one.trans hK) H.size.2)) (norm_nonneg _)
  have h₁ := (measurable H.gradient_χ_continuous).const_smul Λ
  have h₂ := (measurable H.dP_continuous).mul (measurable H.χ_continuous)
  have h₃ := measurable H.Dt_χ_continuous
  have hh : eLpNorm (Λ • H.length (H.gradient H.χ)) 2 (slab s) ≤
      ENNReal.ofReal Λ * ENNReal.ofReal (K₀*η) := by
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (zero_le_one.trans hΛ)]
    exact mul_le_mul_right hg (ENNReal.ofReal Λ)
  refine (eLpNorm_add_le (h₁.add h₂) h₃ (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((add_le_add ((eLpNorm_add_le h₁ h₂ (by norm_num)).trans (add_le_add hh hn)) ht).trans_eq ?_)
  rw [weightCost,add_mul,add_mul,one_mul,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (zero_le_one.trans hΛ)]
  simp only [ENNReal.ofReal_mul (zero_le_one.trans hK)]

theorem coordMajorant_nonneg (x : X) : 0 ≤ H.coordinateMajorant x :=
  add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (H.length_nonneg _ _))
    (Real.sqrt_nonneg _)) (integral_nonneg (fun _ => H.weight_nonneg _))

theorem initialGradient_continuous : Continuous H.initialGradient := by
  have hg := (ParallelFrame.matrix_regular (H.P 0)).continuous_fderiv (by simp)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    hg.clm_apply (continuous_const (y := Sobolev.axis i)))

theorem coordMajorant_bound :
    eLpNorm H.coordinateMajorant 2 volume ≤ ENNReal.ofReal (majorantCost K₀ Λ * (K₀*η)) := by
  have hΛ := H.one_le
  have hK := H.one_le_K₀
  have hη := H.size.1
  have ht : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr H.time.1.le
  have h₀ : eLpNorm H.initialGradient 2 volume ≤ ENNReal.ofReal (K₀*η) :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans H.initial_bound))
  have h₁ : H.cap H.χ 2 ≤ ENNReal.ofReal (K₀*η) :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans H.ordinary_bound)))
  have hχ := cap_norm (H.P 0) (fun x => H.length H.χ (0,x)) (Or.inl rfl) h₁
  have he := H.initialLength_bound (Or.inl rfl)
  unfold initialLength at he
  rw [eLpNorm_enorm] at he
  have hw := (ParallelFrame.integral_two H.time H.weight_continuous).trans H.weight_bound
  have hc₀ := H.initialGradient_continuous.norm.aestronglyMeasurable (μ := volume)
  have hc₁ := (RaySup.slice H.χ_continuous ht).aestronglyMeasurable (μ := volume)
  have hc₂ := (RaySup.slice H.frameDerivative_continuous ht).aestronglyMeasurable (μ := volume)
  have hc₃ := (ParallelFrame.ray_continuous ht.2 H.weight_continuous).aestronglyMeasurable
    (μ := volume)
  have h₀' : eLpNorm (fun x => ‖H.initialGradient x‖) 2 volume ≤ ENNReal.ofReal (K₀*η) := by
    rwa [eLpNorm_norm]
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hh := (eLpNorm_add_le hc₀ hc₁ hp).trans (add_le_add h₀' hχ)
  have hh' := (eLpNorm_add_le (hc₀.add hc₁) hc₂ hp).trans (add_le_add hh he)
  refine ((eLpNorm_add_le ((hc₀.add hc₁).add hc₂) hc₃ hp).trans (add_le_add hh' hw)).trans_eq ?_
  unfold majorantCost weightCost
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end BroadFace
end Curvature.Optical
