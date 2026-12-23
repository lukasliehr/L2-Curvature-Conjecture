import Curvature.Measure.SliceBounds
import Curvature.ProductSlab.Completed.Curves
import Curvature.ProductSlab.Impulse.Multiplier
import Curvature.Restart.Completed.Spaces.Metrics

/-!
# Multiplication by the lapse on the homogeneous space

Lemma `st:homrestart:distributional:lapse`. For a smooth lapse on `[0,S] × ℝ³` with `0 < n ≤ 1` and
`N = ess sup ‖∂n(s)‖₃ < ∞` the bound N holds on every closed slice, so multiplication by `n(s)` has
norm at most `1 + 4N` on H for every `s ∈ [0,S]`. The orbits are continuous for compact smooth
functions by uniform convergence on the support, and for all classes by density and the uniform
bound. The scalars are real or complex.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology Curvature.Sobolev.Homogeneous

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Sobolev Sobolev.Homogeneous
open Restart.Completed (arr arrE slice_smooth spatial_continuous)

/-- The vectors with continuous orbits under a bounded family of operators form a closed set. -/
theorem isClosed_orbits {𝕜 X Y T : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [TopologicalSpace T]
    {L : T → X →L[𝕜] Y} {I : Set T} {C : ℝ} (hL : ∀ t ∈ I, ‖L t‖ ≤ C) :
    IsClosed {x | ContinuousOn (fun t => L t x) I} := by
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  have h : TendstoUniformlyOn (fun j t => L t (u j)) (fun t => L t x) atTop I := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hd : Tendsto (fun j => |C| * ‖x - u j‖) atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := x)).sub hx).norm.const_mul |C|
      rwa [sub_self,norm_zero,mul_zero] at h
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with j hj t ht
    rw [dist_eq_norm,← map_sub]
    exact ((L t).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right
      ((hL t ht).trans (le_abs_self C)) (norm_nonneg _)).trans_lt hj)
  exact h.continuousOn (.of_forall hu)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [FiniteDimensional ℝ E]

/-- The number `N = ess sup_{0≤s≤S} ‖∂n(s)‖_{L³(dx)}`. -/
def lapseSlope (n : ℝ × Domain 3 → ℝ) (S : ℝ) : ℝ≥0∞ :=
  essSup (fun s => eLpNorm (fun x => arr (fderiv ℝ (fun y => n (s,y)) x)) 3 volume)
    (volume.restrict (Icc 0 S))

/-- A lapse which is smooth up to the caps, with `0 < n ≤ 1` and `N < ∞`. -/
structure Lapse (n : ℝ × Domain 3 → ℝ) (S : ℝ) : Prop where
  pos : 0 < S
  smooth : ContDiffOn ℝ ∞ n (Icc 0 S ×ˢ univ)
  bound : ∀ s ∈ Icc 0 S, ∀ x, n (s,x) ∈ Ioc (0:ℝ) 1
  slope : lapseSlope n S < ⊤

namespace Lapse

variable {n : ℝ × Domain 3 → ℝ} {S : ℝ} (h : Lapse n S)
include h

theorem gradient_continuous : ContinuousOn
    (fun z : ℝ × Domain 3 => arr (fderiv ℝ (fun y => n (z.1,y)) z.2)) (Icc 0 S ×ˢ univ) :=
  (arrE 3 ℝ).continuous.comp_continuousOn
    (spatial_continuous (f := fun t x => n (t,x)) h.pos h.smooth)

/-- The essential bound of the gradient holds on every closed slice, caps included. -/
theorem slope_le {s : ℝ} (hs : s ∈ Icc 0 S) :
    eLpNorm (fun x => arr (fderiv ℝ (fun y => n (s,y)) x)) 3 volume ≤ lapseSlope n S := by
  have hb := (SliceBounds.slice_bounds_on h.pos (J := fun _ => 1) continuousOn_const
    h.gradient_continuous.norm (p := 3) (by norm_num)).2
  have he (t : ℝ) : SliceBounds.size (fun _ => 1)
      (fun z : ℝ × Domain 3 => ‖arr (fderiv ℝ (fun y => n (z.1,y)) z.2)‖) 3 t =
        eLpNorm (fun x => arr (fderiv ℝ (fun y => n (t,y)) x)) 3 volume := by
    rw [SliceBounds.size,eLpNorm_norm,ENNReal.ofReal_one,withDensity_const,one_smul,
      ENNReal.ofReal_ofNat]
  rw [show SliceBounds.size (fun _ => 1) (fun z : ℝ × Domain 3 =>
    ‖arr (fderiv ℝ (fun y => n (z.1,y)) z.2)‖) 3 = _ from funext he,
    restrict_Ioo_eq_restrict_Icc] at hb
  exact (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
    eLpNorm (fun x => arr (fderiv ℝ (fun y => n (t,y)) x)) 3 volume) s hs).trans hb.le

/-- Every slice of the lapse is an admissible multiplier. -/
theorem multiplier {s : ℝ} (hs : s ∈ Icc 0 S) : Multiplier fun x => n (s,x) where
  smooth := slice_smooth (f := fun t x => n (t,x)) h.smooth hs
  bound x := abs_le.mpr ⟨by linarith [(h.bound s hs x).1],(h.bound s hs x).2⟩
  slope := (h.slope_le hs).trans_lt h.slope

/-- Multiplication by `n(s)` has norm at most `1 + 4N` for every time of the closed interval. -/
theorem norm_le {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖multiply 𝕜 E fun x => n (s,x)‖ ≤ 1 + 4 * (lapseSlope n S).toReal := by
  refine (multiply_norm (h.multiplier hs)).trans ?_
  have := ENNReal.toReal_mono h.slope.ne (h.slope_le hs)
  linarith

/-- The orbit of a compact smooth function is continuous. -/
theorem continuous_test (φ : Test E) :
    ContinuousOn (fun s => multiply 𝕜 E (fun x => n (s,x)) (testClass 𝕜 φ)) (Icc 0 S) := by
  intro s₀ hs₀
  let f : ℝ × Domain 3 → Gradient 3 E := fun z =>
    productGradient (fun y => n (z.1,y)) φ (classicalGradient φ) z.2
  have hg : Continuous (classicalGradient φ) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf : ContinuousOn f (Icc 0 S ×ˢ univ) :=
    (h.smooth.continuousOn.smul (hg.comp continuous_snd).continuousOn).add
      (spread_continuous.comp_continuousOn
        (h.gradient_continuous.prodMk (φ.continuous.comp continuous_snd).continuousOn))
  have hz (t : ℝ) {x : Domain 3} (hx : x ∉ tsupport φ) : f (t,x) = 0 := by
    have h₁ : classicalGradient φ x = 0 := by
      ext j
      change fderiv ℝ φ x (axis j) = 0
      rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]
    have h₂ : spread (arr (fderiv ℝ (fun y => n (t,y)) x)) (φ x) = 0 := by
      rw [← norm_eq_zero,spread_norm,image_eq_zero_of_notMem_tsupport hx,norm_zero,mul_zero]
    change _ • classicalGradient φ x + spread _ _ = 0
    rw [h₁,h₂,smul_zero,add_zero]
  have he {s : ℝ} (hs : s ∈ Icc 0 S) :
      ((multiply 𝕜 E (fun x => n (s,x)) (testClass 𝕜 φ)).gradient : Domain 3 → Gradient 3 E)
        =ᵐ[volume] fun x => f (s,x) := by
    filter_upwards [multiply_gradient (h.multiplier hs) (testClass 𝕜 φ),
      testClass_value (𝕜 := 𝕜) φ,testClass_gradient (𝕜 := 𝕜) φ] with x h₁ h₂ h₃
    rw [h₁]
    change _ • _ + spread _ _ = _ • _ + spread _ _
    rw [h₂,h₃]
  have ht := slices_tendsto φ.hasCompactSupport.isCompact
    (hf.mono (prod_mono_right (subset_univ _))) hs₀
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd : ((multiply 𝕜 E (fun x => n (s,x)) (testClass 𝕜 φ) -
      multiply 𝕜 E (fun x => n (s₀,x)) (testClass 𝕜 φ)).gradient : Domain 3 → Gradient 3 E)
        =ᵐ[volume] fun x => f (s,x) - f (s₀,x) := by
    rw [gradient_sub]
    exact (Lp.coeFn_sub _ _).trans ((he hs).sub (he hs₀))
  rw [← DotH1.norm_gradient,Lp.norm_def,eLpNorm_congr_ae hd,Function.comp_apply,
    eLpNorm_restrict_eq_of_support_subset]
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  rw [hz s hx,hz s₀ hx,sub_zero]

/-- The orbit `s ↦ n(s)g` is continuous in H on the closed interval, for every class g. -/
theorem continuousOn (g : DotH1 𝕜 E) :
    ContinuousOn (fun s => multiply 𝕜 E (fun x => n (s,x)) g) (Icc 0 S) :=
  testClass_dense.induction_on g (isClosed_orbits fun _ hs => h.norm_le hs) h.continuous_test

/-- Lemma `st:homrestart:distributional:lapse`. Multiplication by `n(s)` is the bounded operator
with the representatives `n(s,·)g`, its norm on H is at most `1 + 4N` for every `s ∈ [0,S]`, and its
orbits are continuous. -/
theorem lapse_multiplication :
    (∀ s ∈ Icc 0 S, ∀ g : DotH1 𝕜 E,
      ((multiply 𝕜 E (fun x => n (s,x)) g).value : Domain 3 → E) =ᵐ[volume]
        fun x => n (s,x) • g.value x) ∧
    (∀ s ∈ Icc 0 S, ‖multiply 𝕜 E fun x => n (s,x)‖ ≤ 1 + 4 * (lapseSlope n S).toReal) ∧
    ∀ g : DotH1 𝕜 E, ContinuousOn (fun s => multiply 𝕜 E (fun x => n (s,x)) g) (Icc 0 S) :=
  ⟨fun _ hs g => multiply_value (h.multiplier hs) g,fun _ hs => h.norm_le hs,h.continuousOn⟩

end Lapse

end Curvature.ProductSlab.Impulse
