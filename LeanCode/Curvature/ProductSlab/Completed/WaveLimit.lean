import Curvature.ProductSlab.Completed.PathUnique

/-!
# Passing to the limit in the wave equation

For `st:fd160-1:path-limit`. Curves with a joint representative and finite norms in `L¹(I;L²(B))`
for every ball B define distributions on the open strip, and convergence in all of these norms gives
convergence on every test. Hence `∂_tφ = nW` and `□φ = F` pass to the limit.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
open scoped Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Square ofFunction ofFunction_apply)
open Wave.Normal

variable {a b Λ : ℝ} {u v w : ℝ → Space → ℂ} {f : ℝ × Space → ℂ}

/-- The norm in `L¹(I;L²(B_r))`. -/
def cylinderNorm (a b r : ℝ) (u : ℝ → Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, eLpNorm (u t) 2 (volume.restrict (ball 0 r))

/-- Curves with a joint representative which are in `L¹(I;L²(B))` for each ball B. -/
structure SourceCurve (a b : ℝ) (u : ℝ → Space → ℂ) : Prop where
  joint : ∃ f, Joint a b u f
  finite : ∀ r, cylinderNorm a b r u < ⊤

/-- Convergence in `L¹(I;L²(B))` for each ball B. -/
def LocalLimit (a b : ℝ) (u : ℕ → ℝ → Space → ℂ) (v : ℝ → Space → ℂ) : Prop :=
  ∀ r, Tendsto (fun j => cylinderNorm a b r fun t x => u j t x - v t x) atTop (𝓝 0)

/-- Convergence in `C(I;L²(B))` for each ball B. -/
def UniformLimit (a b : ℝ) (u : ℕ → ℝ → Space → ℂ) (v : ℝ → Space → ℂ) : Prop :=
  ∀ r : ℝ, Tendsto (fun j => ⨆ t : Icc a b,
    eLpNorm (fun x => u j t x - v t x) 2 (volume.restrict (ball 0 r))) atTop (𝓝 0)

instance ball_finite (r : ℝ) : IsFiniteMeasure ((volume : Measure Space).restrict (ball 0 r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

theorem cylinderNorm_congr (h : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume] v t) (r : ℝ) :
    cylinderNorm a b r u = cylinderNorm a b r v := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with t ht using eLpNorm_congr_ae (ae_restrict_of_ae ht)

theorem cylinderNorm_le {r : ℝ} {C : ℝ≥0∞} (h : ∀ t ∈ Icc a b,
    eLpNorm (u t) 2 (volume.restrict (ball 0 r)) ≤ C) :
    cylinderNorm a b r u ≤ C * ENNReal.ofReal (b - a) := by
  refine (setLIntegral_mono' measurableSet_Icc h).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc]

theorem UniformLimit.toLocal {u : ℕ → ℝ → Space → ℂ} (h : UniformLimit a b u v) :
    LocalLimit a b u v := fun r => by
  have h₁ := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (b - a)) (h r)
    (.inr ENNReal.ofReal_ne_top)
  rw [zero_mul] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => cylinderNorm_le fun t ht => ?_
  exact le_iSup (fun t : Icc a b => eLpNorm (fun x => u j t x - v t x) 2
    (volume.restrict (ball 0 r))) ⟨t,ht⟩

/-- The `L¹` norm of a joint representative on a cylinder. -/
theorem joint_one (hf : Joint a b u f) (r : ℝ) : ∫⁻ z in Icc a b ×ˢ ball 0 r, ‖f z‖ₑ ≤
    cylinderNorm a b r u * volume (ball (0 : Space) r) ^ (1/2:ℝ) := by
  rw [strip_measure,lintegral_prod _ hf.measurable.enorm.aemeasurable,cylinderNorm,
    ← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)]
  refine lintegral_mono_ae ?_
  filter_upwards [hf.slices] with t ht
  have hm : AEStronglyMeasurable (fun x => f (t,x))
      ((volume : Measure Space).restrict (ball 0 r)) :=
    (hf.measurable.comp measurable_prodMk_left).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hm
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ,
    eLpNorm_congr_ae (ae_restrict_of_ae ht)] at h
  refine h.trans_eq ?_
  norm_num

theorem LocalCurve.source (h : LocalCurve a b u) : SourceCurve a b u :=
  ⟨h.joint,fun r => by
    obtain ⟨C,-,hC⟩ := h.bounded r
    exact (cylinderNorm_le hC).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top)⟩

namespace SourceCurve

theorem congr (h : SourceCurve a b u) (he : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume] v t) :
    SourceCurve a b v :=
  let ⟨f,hf⟩ := h.joint
  ⟨⟨f,hf.congr he⟩,fun r => (cylinderNorm_congr he r).symm.trans_lt (h.finite r)⟩

theorem locally (h : SourceCurve a b u) (hf : Joint a b u f) :
    LocallyIntegrableOn f (Icc a b ×ˢ univ) volume := by
  intro z _
  refine ⟨Icc a b ×ˢ ball 0 (‖z.2‖ + 1),?_,hf.measurable.aestronglyMeasurable,?_⟩
  · refine mem_nhdsWithin.mpr ⟨univ ×ˢ ball 0 (‖z.2‖ + 1),isOpen_univ.prod isOpen_ball,
      ⟨mem_univ _,by simp⟩,fun w hw => ⟨hw.2.1,hw.1.2⟩⟩
  · exact (joint_one hf _).trans_lt (ENNReal.mul_lt_top (h.finite _)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne))

theorem apply (h : SourceCurve a b u) (ψ : 𝓓(openStrip a b, ℝ)) :
    stripDist a b u ψ = ∫ t, ∫ x, ψ (t,x) • u t x := by
  obtain ⟨f,hf⟩ := h.joint
  exact hf.strip_apply (h.locally hf) ψ

end SourceCurve

/-- A test on the open strip is bounded and supported in a bounded cylinder. -/
theorem test_strip_cylinder (ψ : 𝓓(openStrip a b, ℝ)) : ∃ C r : ℝ, ∀ z,
    ‖ψ z‖ₑ ≤ (Icc a b ×ˢ ball (0 : Space) r).indicator (fun _ => ENNReal.ofReal C) z := by
  obtain ⟨C,hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  obtain ⟨r,hr⟩ := (ψ.hasCompactSupport.isCompact.image continuous_snd).isBounded.subset_ball 0
  refine ⟨C,r,fun z => ?_⟩
  by_cases hz : z ∈ tsupport ψ
  · rw [indicator_of_mem (show z ∈ Icc a b ×ˢ ball (0 : Space) r from
      ⟨(openStrip_subset (ψ.tsupport_subset hz)).1,hr ⟨z,hz,rfl⟩⟩),← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC z)
  · rw [image_eq_zero_of_notMem_tsupport hz,enorm_zero]
    exact zero_le

/-- Convergence of the distributions on every test. -/
theorem stripDist_tendsto {u : ℕ → ℝ → Space → ℂ} (hu : ∀ j, SourceCurve a b (u j))
    (hv : SourceCurve a b v) (h : LocalLimit a b u v) (ψ : 𝓓(openStrip a b, ℝ)) :
    Tendsto (fun j => stripDist a b (u j) ψ) atTop (𝓝 (stripDist a b v ψ)) := by
  obtain ⟨C,r,hψ⟩ := test_strip_cylinder ψ
  obtain ⟨g,hg⟩ := hv.joint
  choose f hf using fun j => (hu j).joint
  have hb (j : ℕ) : ‖stripDist a b (u j) ψ - stripDist a b v ψ‖ₑ ≤ ENNReal.ofReal C *
      (cylinderNorm a b r (fun t x => u j t x - v t x) *
        volume (ball (0 : Space) r) ^ (1/2:ℝ)) := by
    have i₁ := ((hu j).locally (hf j)).mono_set openStrip_subset
    have i₂ := (hv.locally hg).mono_set openStrip_subset
    rw [stripDist_eq (hf j) ((hu j).locally (hf j)),stripDist_eq hg (hv.locally hg),
      ofFunction_apply i₁,ofFunction_apply i₂,← integral_sub
        (Sobolev.integrable_test_smul i₁ ψ) (Sobolev.integrable_test_smul i₂ ψ)]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ z, ‖ψ z • f j z - ψ z • g z‖ₑ
        ≤ ∫⁻ z, (Icc a b ×ˢ ball (0 : Space) r).indicator
            (fun z => ENNReal.ofReal C * ‖(f j - g) z‖ₑ) z := by
          refine lintegral_mono fun z => ?_
          rw [← smul_sub,enorm_smul]
          refine (mul_le_mul_left (hψ z) _).trans_eq ?_
          by_cases hz : z ∈ Icc a b ×ˢ ball (0 : Space) r
          · rw [indicator_of_mem hz,indicator_of_mem hz]
            rfl
          · rw [indicator_of_notMem hz,indicator_of_notMem hz,zero_mul]
      _ = ENNReal.ofReal C * ∫⁻ z in Icc a b ×ˢ ball (0 : Space) r, ‖(f j - g) z‖ₑ := by
          rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_ball),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          gcongr
          exact joint_one ((hf j).sub hg) r
  refine tendsto_iff_enorm_sub_tendsto_zero.mpr ?_
  have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (ENNReal.Tendsto.mul_const
    (b := volume (ball (0 : Space) r) ^ (1/2:ℝ)) (h r) (.inr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)))
    (.inr ENNReal.ofReal_ne_top)
  rw [zero_mul,mul_zero] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le) hb

section Products

variable {c : ℝ × Space → ℝ}

theorem coefficient_bound (hc : ContinuousOn c (Icc a b ×ˢ univ)) (r : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ ball (0 : Space) r, ‖c (t,x)‖ ≤ C := by
  have hK := isCompact_Icc (a := a) (b := b) |>.prod (isCompact_closedBall (0 : Space) r)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hc.mono (prod_mono subset_rfl (subset_univ _)))
  exact ⟨C,fun t ht x hx => hC (t,x) ⟨ht,ball_subset_closedBall hx⟩⟩

theorem smul_bound {C r t : ℝ} (hC : ∀ x ∈ ball (0 : Space) r, ‖c (t,x)‖ ≤ C) (u : Space → ℂ) :
    eLpNorm (fun x => c (t,x) • u x) 2 (volume.restrict (ball 0 r)) ≤
      ENNReal.ofReal C * eLpNorm u 2 (volume.restrict (ball 0 r)) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem UniformLimit.smul {u : ℕ → ℝ → Space → ℂ} (h : UniformLimit a b u v)
    (hc : ContinuousOn c (Icc a b ×ˢ univ)) :
    UniformLimit a b (fun j t x => c (t,x) • u j t x) fun t x => c (t,x) • v t x := fun r => by
  obtain ⟨C,hC⟩ := coefficient_bound hc r
  have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (h r) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => iSup_le fun t => ?_
  simp only [← smul_sub]
  refine (smul_bound (hC t t.2) _).trans ?_
  gcongr
  exact le_iSup (fun t : Icc a b => eLpNorm (fun x => u j t x - v t x) 2
    (volume.restrict (ball 0 r))) t

theorem LocalLimit.smul {u : ℕ → ℝ → Space → ℂ} (h : LocalLimit a b u v)
    (hc : ContinuousOn c (Icc a b ×ˢ univ)) :
    LocalLimit a b (fun j t x => c (t,x) • u j t x) fun t x => c (t,x) • v t x := fun r => by
  obtain ⟨C,hC⟩ := coefficient_bound hc r
  have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (h r) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  refine le_trans ?_ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  simp only [← smul_sub]
  exact smul_bound (hC t ht) _

end Products

/-- The equations `∂_tφ = nW` and `□φ = F` in the sense of distributions on the open strip. -/
structure WaveEquation (N : NormalMetric a b Λ) (φ W F : ℝ → Space → ℂ) : Prop where
  time : (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) =
    stripDist a b fun t x => N.n (t,x) • W t x
  box : N.box strip_sub (stripDist a b φ) = stripDist a b F

/-- The wave equation is closed under local convergence. -/
theorem WaveEquation.limit {N : NormalMetric a b Λ} {φ W F : ℕ → ℝ → Space → ℂ}
    {φ₀ W₀ F₀ : ℝ → Space → ℂ} (h : ∀ j, WaveEquation N (φ j) (W j) (F j))
    (hφ : ∀ j, SourceCurve a b (φ j)) (hφ₀ : SourceCurve a b φ₀)
    (hW : ∀ j, LocalCurve a b (W j)) (hW₀ : LocalCurve a b W₀)
    (hF : ∀ j, SourceCurve a b (F j)) (hF₀ : SourceCurve a b F₀) (l₁ : LocalLimit a b φ φ₀)
    (l₂ : LocalLimit a b W W₀) (l₃ : LocalLimit a b F F₀) : WaveEquation N φ₀ W₀ F₀ := by
  have hn := N.smooth_n.continuousOn
  constructor
  · ext ψ
    rw [Distribution.lineDerivOp_apply_apply]
    refine tendsto_nhds_unique (stripDist_tendsto hφ hφ₀ l₁ _) ?_
    refine (stripDist_tendsto (fun j => ((hW j).smul hn).source) (hW₀.smul hn).source
      (l₂.smul hn) ψ).congr fun j => ?_
    rw [← Distribution.lineDerivOp_apply_apply,(h j).time]
  · ext ψ
    rw [N.box_apply]
    refine tendsto_nhds_unique (stripDist_tendsto hφ hφ₀ l₁ _) ?_
    refine (stripDist_tendsto hF hF₀ l₃ ψ).congr fun j => ?_
    rw [← N.box_apply strip_sub,(h j).box]

end Curvature.ProductSlab
