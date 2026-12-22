import Curvature.Elliptic.ReferenceLapse.Background.Cutoffs
import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Optical.Estimates.Cutoff

/-!
# Dilated cutoffs in a comparable global chart

For `st:fd154-2:lapse-gradient` and `st:a20-reference-potential:supremum`. The cutoff `b(x/ρ)`
read in the global chart is one on `|x| ≤ ρ` and vanishes for `|x| ≥ 2ρ`. Its differential is at
most `√Λ L₁/ρ` in the metric and the volume of `|x| < 2ρ` is at most a multiple of `ρ³`.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.ReferenceLapse (Background.b Background.L₁ Background.cutoff_b
  Background.cutoff_bounds)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (c : Diffeomorph I I M X ∞) {ρ : ℝ} {p : M}

/-- The cutoff `b(x/ρ)` in the chart c. -/
def cutoff (ρ : ℝ) (p : M) : ℝ := Background.b (ρ⁻¹ • c p)

theorem cutoff_smooth (ρ : ℝ) : ContMDiff I ℝ₀ ∞ (cutoff c ρ) :=
  (Background.cutoff_b.1.comp (contDiff_const_smul ρ⁻¹)).contMDiff.comp c.contMDiff

theorem cutoff_range (ρ : ℝ) (p : M) : cutoff c ρ p ∈ Icc (0:ℝ) 1 := Background.cutoff_b.2.2.2.1 _

theorem cutoff_compact (hρ : 0 < ρ) : HasCompactSupport (cutoff c ρ) :=
  (Background.cutoff_b.2.1.comp_smul (inv_ne_zero hρ.ne')).comp_homeomorph c.toHomeomorph

theorem cutoff_one (hρ : 0 < ρ) (hp : ‖c p‖ ≤ ρ) : cutoff c ρ p = 1 := by
  refine Background.cutoff_b.2.2.2.2.1 ?_
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hρ).le,
    inv_mul_le_iff₀ hρ,mul_one]
  exact hp

theorem cutoff_zero (hρ : 0 < ρ) (hp : 2 * ρ ≤ ‖c p‖) : cutoff c ρ p = 0 := by
  change Background.b (ρ⁻¹ • c p) = 0
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have hb := Background.cutoff_b.2.2.1 h
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hρ).le,
    inv_mul_lt_iff₀ hρ] at hb
  linarith

theorem cutoff_limit (p : M) : ∀ᶠ m : ℕ in atTop, cutoff c (m+1) p = 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖c p‖⌉₊] with m hm
  exact cutoff_one c (by positivity) (((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)).trans
    (by linarith))

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g) {Λ : ℝ}

/-- The differential vanishes inside the inner ball. -/
theorem cutoff_deriv_zero (hρ : 0 < ρ) (hp : ‖c p‖ < ρ) :
    hg.differentialNorm (cutoff c ρ) p = 0 := by
  have he : cutoff c ρ =ᶠ[𝓝 p] fun _ => 1 := by
    have ho : IsOpen {q : M | ‖c q‖ < ρ} := isOpen_lt c.continuous.norm continuous_const
    filter_upwards [ho.mem_nhds hp] with q hq using cutoff_one c hρ (le_of_lt hq)
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp) p
  apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
  rw [DivCurl.differentialNorm_sq hg _ e,he.mfderiv_eq («I» := I) (I' := ℝ₀),mfderiv_const]
  exact Finset.sum_eq_zero fun i _ => zero_pow two_ne_zero

theorem cutoff_deriv (hΛ : 1 ≤ Λ) (h : Comparable (GlobalChart.metric g c) Λ) (hρ : 0 < ρ)
    (p : M) : hg.differentialNorm (cutoff c ρ) p ≤ √Λ * Background.L₁ / ρ := by
  have hp := zero_lt_one.trans_le hΛ
  have hd := (CoordinateDensity.differential_bounds hg c.symm hΛ h (f := cutoff c ρ) (y := c p)
    ((cutoff_smooth c ρ).mdifferentiable (by simp) _)).1
  rw [GlobalChart.differentialLength_eq hg,c.symm_apply_apply,Real.rpow_neg hp.le,
    ← Real.sqrt_eq_rpow,inv_mul_le_iff₀ (Real.sqrt_pos.mpr hp)] at hd
  refine hd.trans ?_
  have he : cutoff c ρ ∘ c.symm = fun y => Background.b (ρ⁻¹ • y) :=
    funext fun y => by rw [Function.comp_apply,cutoff,c.apply_symm_apply]
  have hb : classicalGradient (fun y => Background.b (ρ⁻¹ • y)) (c p) =
      ρ⁻¹ • Extension.Ball.Density.D₁ Background.b (ρ⁻¹ • c p) := by
    ext j
    change fderiv ℝ (fun y => Background.b (ρ⁻¹ • y)) (c p) _ = _
    rw [Optical.fderiv_dilate (Background.cutoff_b.1.differentiable (by simp))]
    rfl
  rw [he,hb,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hρ).le,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Background.cutoff_bounds.2.2.2.2 _).1 (inv_pos.mpr hρ).le

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The volume of a coordinate ball. -/
theorem ball_measure (hΛ : 1 ≤ Λ) (h : Comparable (GlobalChart.metric g c) Λ) (hρ : 0 ≤ ρ) :
    volumeMeasure hg {p | ‖c p‖ < ρ} ≤
      ENNReal.ofReal (Λ ^ (3/2:ℝ) * volume.real (ball (0 : X) 1) * ρ ^ 3) := by
  have hp := zero_lt_one.trans_le hΛ
  have hs := (GlobalChart.riemannian c hg).symm
  have he : {p | ‖c p‖ < ρ} = c ⁻¹' ball (0 : X) ρ := by
    ext q
    simp
  have hv : volumeMeasure hg (c ⁻¹' ball (0 : X) ρ) =
      CoordinateDensity.measure (GlobalChart.metric g c) (ball 0 ρ) := by
    rw [← Measure.map_apply c.continuous.measurable measurableSet_ball]
    exact congrArg (fun μ : Measure X => μ (ball 0 ρ)) (GlobalChart.volume_map c hg)
  rw [he,hv]
  refine (CoordinateDensity.measure_le hs hΛ h _).trans_eq ?_
  have hf : volume (ball (0 : X) 1) = ENNReal.ofReal (volume.real (ball (0 : X) 1)) :=
    (ofReal_measureReal measure_ball_lt_top.ne).symm
  rw [Measure.smul_apply,smul_eq_mul,Measure.addHaar_ball volume _ hρ,finrank_euclideanSpace_fin,hf,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

end Curvature.ReferenceLapse
