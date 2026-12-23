import Curvature.ProductSlab.Completed.Local
import Curvature.Restart.Completed.Distributions
import Curvature.Wave.Normal.ClassicalWeak

/-!
# Curves which are continuous in `L²` of every ball

For `st:fd160-1:path-unique`. A local curve assigns to each time of `[a,b]` a function which is
square integrable on bounded balls, with continuity in `L²(B)` for each ball B, and has a joint
Borel representative. It defines a distribution on the open strip, through the time integral of its
slice pairings. Continuous functions on the closed strip and their products with local curves are
local curves.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (ofFunction ofFunction_apply)
open Wave.Normal (test_off ofFunction_congr)

section Uniform

variable {E : Type*} [NormedAddCommGroup E] {I : Set ℝ} {K : Set Space} {f : ℝ × Space → E}

theorem indicator_measurable [MeasurableSpace E] [BorelSpace E] {S : Set (ℝ × Space)}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) : Measurable (S.indicator f) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hf.measurable_piecewise continuous_zero.continuousOn hS

/-- A continuous function on a product with a compact set is uniformly continuous in time. -/
theorem uniform_slices (hK : IsCompact K) (hf : ContinuousOn f (I ×ˢ K)) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ m : ℝ → ℝ, Tendsto m (𝓝[I] t₀) (𝓝 0) ∧ ∀ t ∈ I, 0 ≤ m t ∧
      ∀ x ∈ K, ‖f (t,x) - f (t₀,x)‖ ≤ m t := by
  have hs {t : ℝ} (ht : t ∈ I) : ContinuousOn (fun x => ‖f (t,x) - f (t₀,x)‖) K :=
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht,hx⟩).sub
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht₀,hx⟩)).norm
  refine ⟨fun t => sSup ((fun x => ‖f (t,x) - f (t₀,x)‖) '' K),?_,fun t ht => ⟨?_,fun x hx =>
    le_csSup (hK.image_of_continuousOn (hs ht)).bddAbove ⟨x,hx,rfl⟩⟩⟩
  · refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨v,hv,h⟩ := hK.mem_uniformity_of_prod (f := fun t x => f (t,x)) hf ht₀
      (Metric.dist_mem_uniformity (half_pos he))
    filter_upwards [hv] with t ht
    have h₁ : sSup ((fun x => ‖f (t,x) - f (t₀,x)‖) '' K) ≤ e / 2 := by
      refine Real.sSup_le ?_ (half_pos he).le
      rintro _ ⟨x,hx,rfl⟩
      have h₃ : dist (f (t,x)) (f (t₀,x)) < e / 2 := h t ht x hx
      rw [dist_eq_norm] at h₃
      exact h₃.le
    have h₂ : 0 ≤ sSup ((fun x => ‖f (t,x) - f (t₀,x)‖) '' K) :=
      Real.sSup_nonneg fun _ ⟨_,_,h⟩ => h ▸ norm_nonneg _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h₂]
    linarith
  · exact Real.sSup_nonneg fun _ ⟨_,_,h⟩ => h ▸ norm_nonneg _

/-- Continuity in `L²(K)` of the slices of a continuous function. -/
theorem slices_tendsto (hK : IsCompact K) (hf : ContinuousOn f (I ×ˢ K)) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    Tendsto (fun t => eLpNorm (fun x => f (t,x) - f (t₀,x)) 2 (volume.restrict K)) (𝓝[I] t₀)
      (𝓝 0) := by
  obtain ⟨m,hm,h⟩ := uniform_slices hK hf ht₀
  have h₁ : Tendsto (fun t => volume.restrict K univ ^ (2:ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (m t))
      (𝓝[I] t₀) (𝓝 0) := by
    have h₂ := ENNReal.Tendsto.const_mul (a := volume.restrict K univ ^ (2:ℝ≥0∞).toReal⁻¹)
      (ENNReal.tendsto_ofReal hm) (.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top.ne)))
    rwa [ENNReal.ofReal_zero,mul_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine eLpNorm_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using (h t ht).2 x hx

end Uniform

/-- A curve of functions on space which is continuous in `L²` of every ball. -/
structure LocalCurve (a b : ℝ) (u : ℝ → Space → ℂ) : Prop where
  joint : ∃ f, Joint a b u f
  memLp : ∀ t ∈ Icc a b, ∀ r, MemLp (u t) 2 (volume.restrict (ball 0 r))
  tendsto : ∀ r, ∀ t₀ ∈ Icc a b, Tendsto
    (fun t => eLpNorm (u t - u t₀) 2 (volume.restrict (ball 0 r))) (𝓝[Icc a b] t₀) (𝓝 0)

open Classical in
/-- The distribution on the open strip of a curve with a locally integrable representative. -/
def stripDist (a b : ℝ) (u : ℝ → Space → ℂ) : 𝓓'(openStrip a b, ℂ) :=
  if h : ∃ f, Joint a b u f ∧ LocallyIntegrableOn f (Icc a b ×ˢ univ) volume then
    ofFunction volume (openStrip a b) h.choose else 0

variable {a b : ℝ} {u v : ℝ → Space → ℂ} {f : ℝ × Space → ℂ}

/-- The slice pairings of a curve with a locally integrable representative. -/
theorem joint_pairing (hf : Joint a b u f) (hi : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume)
    (ψ : 𝓓(openStrip a b, ℝ)) : Integrable (fun t => ∫ x, ψ (t,x) • u t x) ∧
      ofFunction volume (openStrip a b) f ψ = ∫ t, ∫ x, ψ (t,x) • u t x := by
  have hi' := hi.mono_set openStrip_subset
  have h := Sobolev.integrable_test_smul hi' ψ
  rw [Measure.volume_eq_prod] at h
  have he : (fun t => ∫ x, ψ (t,x) • f (t,x)) =ᵐ[volume] fun t => ∫ x, ψ (t,x) • u t x := by
    have hs := (ae_restrict_iff' measurableSet_Icc).mp hf.slices
    filter_upwards [hs] with t ht
    by_cases h' : t ∈ Icc a b
    · refine integral_congr_ae ?_
      filter_upwards [ht h'] with x hx
      exact congrArg (ψ (t,x) • ·) hx
    · have h₀ (x : Space) : ψ (t,x) = 0 :=
        test_off ψ fun h => h' (Ioo_subset_Icc_self h.1)
      simp only [h₀,zero_smul]
  refine ⟨h.integral_prod_left.congr he,?_⟩
  rw [ofFunction_apply hi',Measure.volume_eq_prod,integral_prod _ h]
  exact integral_congr_ae he

/-- The distribution does not depend on the joint representative. -/
theorem stripDist_eq (hf : Joint a b u f) (hi : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume) :
    stripDist a b u = ofFunction volume (openStrip a b) f := by
  have h : ∃ f, Joint a b u f ∧ LocallyIntegrableOn f (Icc a b ×ˢ univ) volume := ⟨f,hf,hi⟩
  rw [stripDist,dif_pos h]
  ext ψ
  rw [(joint_pairing h.choose_spec.1 h.choose_spec.2 ψ).2,(joint_pairing hf hi ψ).2]

theorem Joint.strip_apply (hf : Joint a b u f)
    (hi : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume) (ψ : 𝓓(openStrip a b, ℝ)) :
    stripDist a b u ψ = ∫ t, ∫ x, ψ (t,x) • u t x := by
  rw [stripDist_eq hf hi,(joint_pairing hf hi ψ).2]

/-- Only almost every slice matters. -/
theorem stripDist_congr (hf : Joint a b u f)
    (hi : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume)
    (h : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume] v t) : stripDist a b u = stripDist a b v := by
  rw [stripDist_eq hf hi,stripDist_eq (hf.congr h) hi]

namespace LocalCurve

variable (hu : LocalCurve a b u) (hv : LocalCurve a b v)
include hu

/-- The norms on a ball are bounded. -/
theorem bounded (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b,
    eLpNorm (u t) 2 (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal C := by
  let g : Icc a b → Lp ℂ 2 (volume.restrict (ball (0 : Space) r)) :=
    fun t => (hu.memLp t t.2 r).toLp
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t₀ =>
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
      ((tendsto_nhdsWithin_iff_subtype t₀.2 _ _).mp (hu.tendsto r t₀ t₀.2))
  obtain ⟨C,hC⟩ := (isCompact_range hg).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun t ht => ?_⟩
  have h : ‖g ⟨t,ht⟩‖ ≤ max C 0 := (hC _ ⟨⟨t,ht⟩,rfl⟩).trans (le_max_left _ _)
  rw [Lp.norm_toLp] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (hu.memLp t ht r).2.ne (le_max_right _ _)).mpr h

theorem locally (hf : Joint a b u f) : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume := by
  refine strip_integrable fun r => ?_
  haveI : IsFiniteMeasure ((volume : Measure Space).restrict (ball 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨C,_,hC⟩ := hu.bounded r
  refine ⟨hf.measurable.aestronglyMeasurable,?_⟩
  refine (square_prod_le hf.measurable (U := fun _ : ℝ => (1:ℝ)) (c := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top ?_).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (memLp_const 1).2)
  filter_upwards [hf.slices,ae_restrict_mem measurableSet_Icc] with t h₁ h₂
  rw [eLpNorm_congr_ae (ae_restrict_of_ae h₁),enorm_one,mul_one]
  exact hC t h₂

theorem apply (ψ : 𝓓(openStrip a b, ℝ)) : Integrable (fun t => ∫ x, ψ (t,x) • u t x) ∧
    stripDist a b u ψ = ∫ t, ∫ x, ψ (t,x) • u t x := by
  obtain ⟨f,hf⟩ := hu.joint
  exact ⟨(joint_pairing hf (hu.locally hf) ψ).1,hf.strip_apply (hu.locally hf) ψ⟩

/-- Continuity on a ball with any centre. -/
theorem tendsto_ball (y : Space) (r : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) : Tendsto
    (fun t => eLpNorm (u t - u t₀) 2 (volume.restrict (ball y r))) (𝓝[Icc a b] t₀) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hu.tendsto (r + dist y 0) t₀ ht₀) (fun _ => zero_le) fun t => ?_
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (ball_subset_ball' le_rfl))

theorem memLp_bounded {t : ℝ} (ht : t ∈ Icc a b) {K : Set Space} (hK : Bornology.IsBounded K) :
    MemLp (u t) 2 (volume.restrict K) := by
  obtain ⟨r,hr⟩ := hK.subset_ball 0
  exact (hu.memLp t ht r).mono_measure (Measure.restrict_mono_set _ hr)

/-- The product with a continuous function on the closed strip. -/
theorem smul {c : ℝ × Space → ℝ} (hc : ContinuousOn c (Icc a b ×ˢ univ)) :
    LocalCurve a b fun t x => c (t,x) • u t x := by
  have hK (r : ℝ) : ContinuousOn c (Icc a b ×ˢ closedBall 0 r) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  have hball (r : ℝ) : ∀ᵐ x ∂(volume : Measure Space).restrict (ball 0 r), x ∈ closedBall 0 r := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using ball_subset_closedBall hx
  have hb (r : ℝ) : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ closedBall (0 : Space) r, ‖c (t,x)‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 r)).exists_bound_of_continuousOn
      (hK r)
    exact ⟨C,fun t ht x hx => hC _ ⟨ht,hx⟩⟩
  have hm {t : ℝ} (ht : t ∈ Icc a b) (r : ℝ) : AEStronglyMeasurable (fun x => c (t,x))
      ((volume : Measure Space).restrict (ball 0 r)) :=
    ((hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ =>
      ⟨ht,mem_univ _⟩).mono (subset_univ (ball 0 r))).aestronglyMeasurable measurableSet_ball
  refine ⟨?_,fun t ht r => ?_,fun r t₀ ht₀ => ?_⟩
  · obtain ⟨f,hf⟩ := hu.joint
    have hS : MeasurableSet (Icc a b ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
    refine ⟨fun z => (Icc a b ×ˢ univ).indicator c z • f z,?_,?_⟩
    · exact (indicator_measurable hS hc).smul hf.measurable
    · filter_upwards [hf.slices,ae_restrict_mem measurableSet_Icc] with t h₁ h₂
      filter_upwards [h₁] with x hx
      rw [indicator_of_mem (show (t,x) ∈ Icc a b ×ˢ univ from ⟨h₂,mem_univ _⟩)]
      exact congrArg (c (t,x) • ·) hx
  · obtain ⟨C,hC⟩ := hb r
    refine (hu.memLp t ht r).of_le_mul (c := C) ((hm ht r).smul (hu.memLp t ht r).1) ?_
    filter_upwards [hball r] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC t ht x hx) (norm_nonneg _)
  · obtain ⟨C,hC⟩ := hb r
    obtain ⟨m,hm₀,hm₁⟩ := uniform_slices (isCompact_closedBall 0 r) (hK r) ht₀
    set M := eLpNorm (u t₀) 2 (volume.restrict (ball 0 r))
    have h₁ : Tendsto (fun t => ENNReal.ofReal C *
        eLpNorm (u t - u t₀) 2 (volume.restrict (ball 0 r)) + ENNReal.ofReal (m t) * M)
          (𝓝[Icc a b] t₀) (𝓝 0) := by
      have h₂ := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (hu.tendsto r t₀ ht₀)
        (.inr ENNReal.ofReal_ne_top)).add (ENNReal.Tendsto.mul_const (b := M)
          (ENNReal.tendsto_ofReal hm₀) (.inr (hu.memLp t₀ ht₀ r).2.ne))
      rwa [ENNReal.ofReal_zero,mul_zero,zero_mul,add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h₂ := (hu.memLp t ht r).1.sub (hu.memLp t₀ ht₀ r).1
    have he : (fun x => c (t,x) • u t x) - (fun x => c (t₀,x) • u t₀ x) =
        (fun x => c (t,x) • (u t - u t₀) x) + fun x => (c (t,x) - c (t₀,x)) • u t₀ x := by
      funext x
      simp only [Pi.sub_apply,Pi.add_apply]
      module
    rw [he]
    refine (eLpNorm_add_le ((hm ht r).smul h₂) (((hm ht r).sub (hm ht₀ r)).smul
      (hu.memLp t₀ ht₀ r).1) one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
      filter_upwards [hball r] with x hx
      refine (norm_smul (c (t,x)) ((u t - u t₀) x)).trans_le ?_
      exact mul_le_mul_of_nonneg_right (hC t ht x hx) (norm_nonneg _)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
      filter_upwards [hball r] with x hx
      refine (norm_smul (c (t,x) - c (t₀,x)) (u t₀ x)).trans_le ?_
      exact mul_le_mul_of_nonneg_right ((hm₁ t ht).2 x hx) (norm_nonneg _)

theorem const_smul (c : ℝ) : LocalCurve a b fun t x => c • u t x :=
  hu.smul (c := fun _ => c) continuousOn_const

theorem dist_smul (c : ℝ) : stripDist a b (fun t x => c • u t x) = c • stripDist a b u := by
  ext ψ
  change _ = c • stripDist a b u ψ
  rw [((hu.const_smul c).apply ψ).2,(hu.apply ψ).2,← integral_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change ∫ x, ψ (t,x) • c • u t x = c • ∫ x, ψ (t,x) • u t x
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun x => smul_comm _ _ _)

/-- The class of a curve at a time may be changed on a null set of space. -/
theorem congr (h : ∀ t ∈ Icc a b, u t =ᵐ[volume] v t) : LocalCurve a b v := by
  refine ⟨?_,fun t ht r => (hu.memLp t ht r).ae_eq (ae_restrict_of_ae (h t ht)),
    fun r t₀ ht₀ => (hu.tendsto r t₀ ht₀).congr' ?_⟩
  · obtain ⟨f,hf⟩ := hu.joint
    refine ⟨f,hf.congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h t ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact eLpNorm_congr_ae (ae_restrict_of_ae ((h t ht).sub (h t₀ ht₀)))

end LocalCurve

/-- A continuous function on the closed strip gives a local curve. -/
theorem LocalCurve.of_continuous (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    LocalCurve a b fun t x => f (t,x) := by
  have hK (r : ℝ) : ContinuousOn f (Icc a b ×ˢ closedBall 0 r) :=
    hf.mono (prod_mono subset_rfl (subset_univ _))
  have hsub (r : ℝ) : (volume : Measure Space).restrict (ball 0 r) ≤
      volume.restrict (closedBall 0 r) := Measure.restrict_mono_set _ ball_subset_closedBall
  refine ⟨⟨(Icc a b ×ˢ univ).indicator f,?_,?_⟩,fun t ht r => ?_,fun r t₀ ht₀ => ?_⟩
  · exact indicator_measurable (measurableSet_Icc.prod .univ) hf
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine .of_forall fun x => ?_
    exact indicator_of_mem (show (t,x) ∈ Icc a b ×ˢ univ from ⟨ht,mem_univ _⟩) f
  · have hc : ContinuousOn (fun x => f (t,x)) (closedBall (0 : Space) r) :=
      (hK r).comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht,hx⟩
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space) r).exists_bound_of_continuousOn hc
    haveI : IsFiniteMeasure ((volume : Measure Space).restrict (closedBall 0 r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine (MemLp.of_bound (hc.aestronglyMeasurable measurableSet_closedBall) C ?_).mono_measure
      (hsub r)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx using hC x hx
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (slices_tendsto (isCompact_closedBall 0 r) (hK r) ht₀) (fun _ => zero_le)
      fun t => eLpNorm_mono_measure _ (hsub r)

/-- The distribution of a continuous function on the closed strip. -/
theorem stripDist_continuous (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    stripDist a b (fun t x => f (t,x)) = ofFunction volume (openStrip a b) f := by
  have h := LocalCurve.of_continuous hf
  have hj : Joint a b (fun t x => f (t,x)) ((Icc a b ×ˢ univ).indicator f) := by
    refine ⟨?_,?_⟩
    · exact indicator_measurable (measurableSet_Icc.prod .univ) hf
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine .of_forall fun x => ?_
      exact indicator_of_mem (show (t,x) ∈ Icc a b ×ˢ univ from ⟨ht,mem_univ _⟩) f
  rw [stripDist_eq hj (h.locally hj)]
  exact ofFunction_congr (fun z hz => indicator_of_mem (openStrip_subset hz) f)
    ((h.locally hj).mono_set openStrip_subset)

end Curvature.ProductSlab
