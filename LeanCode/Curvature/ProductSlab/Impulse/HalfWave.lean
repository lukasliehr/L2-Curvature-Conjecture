import Curvature.Measure.PolarIntegral
import Curvature.ProductSlab.Impulse.Slab
import Curvature.Strichartz.Parametrix.Pair
import Curvature.Strichartz.Parametrix.Pieces

/-!
# The paired half-wave on smooth annular pairs

The spectral core in Definition `st:fm161-2:impulse-data`. For a smooth pair with compact support
away from the origin `Ph = S_u(λ⁻¹h)` is the sum of two annular integrals. It is smooth up to both
caps and equals `Σ_σ∫_{S²}∫_0^∞ e^{iλu}λh_σ(λω)dλdω` by polar coordinates.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space Sphere σ)
open Angular.Frequency (Sign)
open Coarea (scalar_contMDiff)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Optical.NormalizedPhase.Interval (incl)
open Restart.Completed.Annular
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The component `h_σ` of a pair `(h₊,h₋)`. -/
def component (z : ℂ × ℂ) (ε : Sign) : ℂ := if ε.val = 1 then z.1 else z.2

theorem component_pos (z : ℂ × ℂ) : component z ⟨1,Or.inr rfl⟩ = z.1 := if_pos rfl

theorem component_neg (z : ℂ × ℂ) : component z ⟨-1,Or.inl rfl⟩ = z.2 := if_neg (by norm_num)

/-- The component as a linear map of the pair. -/
def componentL (ε : Sign) : ℂ × ℂ →L[ℝ] ℂ :=
  if ε.val = 1 then ContinuousLinearMap.fst ℝ ℂ ℂ else ContinuousLinearMap.snd ℝ ℂ ℂ

theorem componentL_apply (ε : Sign) (z : ℂ × ℂ) : componentL ε z = component z ε := by
  rw [componentL,component]
  split_ifs <;> rfl

/-- Smooth pairs with compact support in an annulus away from the origin. -/
structure SmoothPair (f : Space → ℂ × ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  away : (0 : Space) ∉ tsupport f

namespace SmoothPair

variable {f : Space → ℂ × ℂ} (hf : SmoothPair f) (ε : Sign)
include hf

theorem continuous_weighted : Continuous fun ξ : Space => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε := by
  have hc : Continuous fun ξ => component (f ξ) ε :=
    ((componentL ε).continuous.comp hf.smooth.continuous).congr fun ξ => componentL_apply ε _
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  by_cases hξ : ξ = 0
  · subst hξ
    refine (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hf.away] with ζ hζ
    rw [image_eq_zero_of_notMem_tsupport hζ,← componentL_apply,map_zero,mul_zero]
  · refine ContinuousAt.mul (ContinuousAt.inv₀ (Complex.continuous_ofReal.comp
      continuous_norm).continuousAt ?_) hc.continuousAt
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)

/-- The density `λ⁻¹h_σ` is square integrable with support in an annulus. -/
theorem annular : Strichartz.Annular fun ξ : Space => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε := by
  have hz : ∀ ξ, ξ ∉ tsupport f → (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε = 0 := fun ξ h => by
    rw [image_eq_zero_of_notMem_tsupport h,← componentL_apply,map_zero,mul_zero]
  obtain ⟨R,hR⟩ := hf.compact.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl 0 hf.away
  refine .of_memLp ((hf.continuous_weighted ε).memLp_of_hasCompactSupport
    (HasCompactSupport.intro hf.compact.isCompact hz)) hδ (r₂ := max R δ + 1)
      ((le_max_right R δ).trans_lt (lt_add_one _)) fun ξ hξ => hz ξ fun h => hξ ⟨?_,?_⟩
  · by_contra hn
    exact hd (mem_ball_zero_iff.mpr (not_le.mp hn)) h
  · exact (mem_closedBall_zero_iff.mp (hR h)).trans ((le_max_left R δ).trans
      (le_add_of_nonneg_right zero_le_one))

end SmoothPair

/-- The half-wave `Ph = S_u(λ⁻¹h)`, the sum over σ of `∫e^{i|ξ|u_σ(·,ξ/|ξ|)}|ξ|⁻¹h_σ(ξ)dξ`. -/
def halfWave (u : Sign → Sphere → Point 3 → ℝ) (f : Space → ℂ × ℂ) (p : Point 3) : ℂ :=
  ∑ ε, waveIntegral (fun q : Point 3 × Sphere => u ε q.2 q.1)
    (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) p

/-- The half-wave depends only on the class of the pair. -/
theorem halfWave_congr {f f' : Space → ℂ × ℂ} (h : f =ᵐ[volume] f')
    (u : Sign → Sphere → Point 3 → ℝ) : halfWave u f = halfWave u f' := by
  funext p
  refine Finset.sum_congr rfl fun ε _ => congrFun (waveIntegral_congr ?_ _) p
  filter_upwards [h] with ξ hξ
  rw [hξ]

theorem extends_clm {E H X F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω}
    {f : X → F} (hf : LocallyExtends I n f) (L : F →L[ℝ] G) :
    LocallyExtends I n fun x => L (f x) := fun p a hp => by
  obtain ⟨g,D,ho,hm,hg,he⟩ := hf p a hp
  exact ⟨fun y => L (g y),D,ho,hm,L.contDiff.comp_contDiffOn hg,fun y hy => congrArg L (he hy)⟩

section Slab

variable {S Λ : ℝ} (G : Slab S Λ) {f : Space → ℂ × ℂ} (hf : SmoothPair f)
include hf

/-- The half-wave of a smooth pair is smooth up to both caps. -/
theorem halfWave_smooth : ContDiffOn ℝ ∞ (halfWave G.u f) (strip 0 S) := by
  refine ContDiffOn.sum fun ε _ => ?_
  let W : Window S := ⟨0,S,G.lt,Subset.rfl⟩
  obtain ⟨r₁,r₂,-,-,hA⟩ := (hf.annular ε).support
  have h : LocallyExtends Optical.NormalizedPhase.Interval.model ∞
      (waveIntegral (fun q : (W.J × Space) × Sphere => G.u ε q.2 (incl q.1))
        fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) :=
    waveIntegral_smooth (G.smooth_u ε) (hf.annular ε).memLp hA
  have hr := strip_smooth W (F := fun p => Complex.reCLM (waveIntegral
    (fun q : Point 3 × Sphere => G.u ε q.2 q.1) (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) p))
    (smoothScalar_iff.mpr (extends_clm h Complex.reCLM)) fun _ => rfl
  have hi := strip_smooth W (F := fun p => Complex.imCLM (waveIntegral
    (fun q : Point 3 × Sphere => G.u ε q.2 q.1) (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) p))
    (smoothScalar_iff.mpr (extends_clm h Complex.imCLM)) fun _ => rfl
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn hr).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hi).mul contDiffOn_const)).congr fun p _ =>
      (Complex.re_add_im _).symm

end Slab

section Polar

theorem wave_integrable {v : Sphere → ℝ} (hv : Continuous v) {g : Space → ℂ}
    (hg : Integrable g volume) : Integrable (fun ξ : Space => if ξ = 0 then 0 else
      Complex.exp (Complex.I * (‖ξ‖:ℂ) * (v (unit ξ) : ℂ)) * g ξ) volume := by
  have hm : Measurable fun ξ : Space => Complex.exp (Complex.I * (‖ξ‖:ℂ) * (v (unit ξ) : ℂ)) :=
    Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp
      measurable_norm)).mul (Complex.measurable_ofReal.comp (hv.measurable.comp unit_measurable)))
  have h := hg.bdd_mul (c := 1) hm.aestronglyMeasurable (.of_forall fun ξ => by
    rw [show Complex.I * (‖ξ‖:ℂ) * (v (unit ξ) : ℂ) = ((‖ξ‖ * v (unit ξ) : ℝ):ℂ) * Complex.I by
      push_cast
      ring,Complex.norm_exp_ofReal_mul_I])
  refine h.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : Space)] with ξ hξ
  rw [if_neg hξ]

theorem unit_ray (θ : Sphere) {r : ℝ} (hr : 0 < r) :
    ‖r • (θ : Space)‖ = r ∧ unit (r • (θ : Space)) = θ := by
  have hn : ‖r • (θ : Space)‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp θ.property,mul_one,Real.norm_of_nonneg hr.le]
  have h0 : r • (θ : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact hr.ne')
  refine ⟨hn,Subtype.ext ?_⟩
  rw [unit_apply h0,hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

/-- Polar coordinates with the angular integral outside. -/
theorem integral_polar_angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : Integrable f volume) :
    ∫ y, f y = ∫ θ : Sphere, (∫ r in Ioi (0:ℝ), r ^ 2 • f (r • (θ : Space))) ∂σ := by
  have hp := measurePreserving_polar_three
  have hi := hp.integrable_comp_of_integrable hf
  have hF := integral_map hp.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at hF
  refine hF.trans ((integral_prod_symm _ hi).trans (integral_congr_ae (.of_forall fun θ => ?_)))
  change ∫ r : Ioi (0:ℝ), f (r.val • (θ : Space)) ∂Measure.volumeIoiPow 2 = _
  rw [Measure.volumeIoiPow,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (integral_subtype_comap measurableSet_Ioi
    fun r : ℝ => r ^ 2 • f (r • (θ : Space)))
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

variable {S Λ : ℝ} (G : Slab S Λ) {f : Space → ℂ × ℂ} (hf : SmoothPair f)
include hf

/-- The half-wave in polar coordinates. -/
theorem halfWave_polar {p : Point 3} (hp : p ∈ strip 0 S) : halfWave G.u f p =
    ∑ ε, ∫ θ : Sphere, (∫ r in Ioi (0:ℝ), Complex.exp (Complex.I * r * G.u ε θ p) *
      (r * component (f (r • (θ : Space))) ε)) ∂σ := by
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hv : Continuous fun θ : Sphere => G.u ε θ p := by
    have hc : Continuous fun θ : Sphere =>
        (((⟨p.1,hp.1⟩,p.2) : Time.Domain.closedInterval G.lt × Space),θ) :=
      continuous_const.prodMk continuous_id
    exact (scalar_contMDiff (G.smooth_u ε)).continuous.comp hc
  rw [waveIntegral,integral_polar_angular (wave_integrable hv (hf.annular ε).integrable)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0:ℝ) < r := hr
  obtain ⟨h₁,h₂⟩ := unit_ray θ hr'
  have h0 : r • (θ : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [h₁]; exact hr'.ne')
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
  change r ^ 2 • (if r • (θ : Space) = 0 then 0 else _) = _
  rw [if_neg h0,h₁,h₂,Complex.real_smul]
  push_cast
  field_simp

end Polar

end Curvature.ProductSlab.Impulse
