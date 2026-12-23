import Curvature.ProductSlab.Completed.ForcingCurves
import Curvature.ProductSlab.Impulse.Multiplier
import Curvature.Wave.Normal.ConeCompare
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Linear calculus and uniqueness for distributions of curves

The uniqueness step in the proof for Definition `st:fm161-2:impulse-data`. A curve of locally square
integrable classes is determined by its distribution on the open strip at almost every time, by
test separation and Fubini. Hence a continuous path in the graph space is determined at every time,
and distributions, transports and wave operators depend linearly on the curve.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
open scoped Curvature.Sobolev.Homogeneous

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (HomOne Graph ofFunction ofFunction_apply mulTest mulDist mulDist_apply)
open Wave (Point)
open Wave.Normal

variable {a b Λ : ℝ} {u v w : ℝ → Space → ℂ}

/-- The open strip has full measure in the closed strip. -/
theorem open_strip_measure : (volume : Measure (ℝ × Space)).restrict (openStrip a b) =
    (stripTime a b).prod volume := by
  have h : (Ioo a b ×ˢ (univ : Set Space) : Set (ℝ × Space)) =ᵐ[volume] Icc a b ×ˢ univ := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (ae_eq_refl _)
  change volume.restrict (Ioo a b ×ˢ univ) = _
  rw [Measure.restrict_congr_set h,strip_measure,Measure.restrict_univ]

/-- Two source curves with the same distribution agree at almost every time. -/
theorem ae_eq_of_stripDist (hu : SourceCurve a b u) (hv : SourceCurve a b v)
    (h : stripDist a b u = stripDist a b v) : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume] v t := by
  obtain ⟨f,hf⟩ := hu.joint
  obtain ⟨g,hg⟩ := hv.joint
  have hi := (hu.locally hf).mono_set openStrip_subset
  have hj := (hv.locally hg).mono_set openStrip_subset
  rw [stripDist_eq hf (hu.locally hf),stripDist_eq hg (hv.locally hg)] at h
  have hz : (fun x => f x - g x) =ᵐ[volume.restrict (openStrip a b)] 0 := by
    refine Sobolev.test_separation (hi.sub hj) fun ψ => ?_
    have h₁ := ofFunction_apply (hi.sub hj) ψ
    rw [Sobolev.test_integral_eq]
    refine h₁.symm.trans ?_
    have h₂ := congrArg (fun T : 𝓓'(openStrip a b, ℂ) => T ψ) (ofFunction_sub hi hj)
    refine h₂.trans ?_
    rw [h,sub_self]
    rfl
  rw [open_strip_measure] at hz
  filter_upwards [Measure.ae_ae_of_ae_prod hz,hf.slices,hg.slices] with t ht h₁ h₂
  filter_upwards [ht,h₁,h₂] with x hx k₁ k₂
  rw [← k₁,← k₂]
  exact sub_eq_zero.mp hx

/-- The distribution depends only on the classes at almost every time. -/
theorem strip_congr_source (hu : SourceCurve a b u) (h : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume] v t) :
    stripDist a b u = stripDist a b v := by
  obtain ⟨f,hf⟩ := hu.joint
  exact stripDist_congr hf (hu.locally hf) h

namespace Source

theorem add (hu : SourceCurve a b u) (hv : SourceCurve a b v) :
    SourceCurve a b (fun t => u t + v t) ∧
      stripDist a b (fun t => u t + v t) = stripDist a b u + stripDist a b v := by
  obtain ⟨f,hf⟩ := hu.joint
  obtain ⟨g,hg⟩ := hv.joint
  have hi := hu.locally hf
  have hj := hv.locally hg
  refine ⟨⟨⟨_,hf.add hg⟩,fun r => ?_⟩,?_⟩
  · refine (lintegral_mono_ae ?_).trans_lt ((lintegral_add_left' ?_ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hu.finite r,hv.finite r⟩))
    · filter_upwards [hf.slices,hg.slices] with t h₁ h₂
      exact eLpNorm_add_le ((hf.measurable.comp measurable_prodMk_left).aestronglyMeasurable.congr
        (ae_restrict_of_ae h₁)) ((hg.measurable.comp measurable_prodMk_left).aestronglyMeasurable
          |>.congr (ae_restrict_of_ae h₂)) one_le_two
    · have hm : Measurable fun t => eLpNorm (fun x => f (t,x)) 2 (volume.restrict (ball 0 r)) := by
        simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
        exact (Measurable.lintegral_prod_right' (hf.measurable.enorm.pow_const _)).pow_const _
      refine ⟨_,hm,?_⟩
      filter_upwards [hf.slices] with t h₁ using
        eLpNorm_congr_ae (EventuallyEq.symm (ae_restrict_of_ae h₁))
  · rw [stripDist_eq (hf.add hg) (hi.add hj),stripDist_eq hf hi,stripDist_eq hg hj]
    ext ψ
    have hi' := hi.mono_set openStrip_subset
    have hj' := hj.mono_set openStrip_subset
    change ofFunction volume (openStrip a b) (f + g) ψ =
      ofFunction volume (openStrip a b) f ψ + ofFunction volume (openStrip a b) g ψ
    rw [ofFunction_apply (hi'.add hj'),ofFunction_apply hi',ofFunction_apply hj',
      ← integral_add (Sobolev.integrable_test_smul hi' ψ) (Sobolev.integrable_test_smul hj' ψ)]
    exact integral_congr_ae (.of_forall fun x => smul_add _ _ _)

theorem smul (c : ℂ) (hu : SourceCurve a b u) :
    SourceCurve a b (fun t => c • u t) ∧
      stripDist a b (fun t => c • u t) = c • stripDist a b u := by
  obtain ⟨f,hf⟩ := hu.joint
  have hi := hu.locally hf
  have hc : Joint a b (fun t => c • u t) (c • f) := ⟨hf.measurable.const_smul c,by
    filter_upwards [hf.slices] with t h₁ using h₁.const_smul c⟩
  have hj : LocallyIntegrableOn (c • f) (Icc a b ×ˢ univ) volume := fun x hx => by
    obtain ⟨V,hV,h⟩ := hi x hx
    exact ⟨V,hV,h.smul c⟩
  refine ⟨⟨⟨_,hc⟩,fun r => ?_⟩,?_⟩
  · have h : ∀ t, eLpNorm (c • u t) 2 (volume.restrict (ball 0 r)) =
        ‖c‖ₑ * eLpNorm (u t) 2 (volume.restrict (ball 0 r)) := fun t => eLpNorm_const_smul _ _ _ _
    change ∫⁻ t in Icc a b, eLpNorm (c • u t) 2 (volume.restrict (ball 0 r)) < ⊤
    simp only [h]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    exact ENNReal.mul_lt_top enorm_lt_top (hu.finite r)
  · rw [stripDist_eq hc hj,stripDist_eq hf hi]
    ext ψ
    have hi' := hi.mono_set openStrip_subset
    change ofFunction volume (openStrip a b) (c • f) ψ =
      c • ofFunction volume (openStrip a b) f ψ
    rw [ofFunction_apply (hj.mono_set openStrip_subset),ofFunction_apply hi',← integral_smul]
    exact integral_congr_ae (.of_forall fun x => smul_comm (ψ x) c (f x))

end Source

section Operators

variable {O : Opens (Point 3)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem deriv_apply (v : Point 3) (T : 𝓓'(O, F)) (ψ : 𝓓(O, ℝ)) :
    (∂_{v} T : 𝓓'(O, F)) ψ = T (-(∂_{v} ψ : 𝓓(O, ℝ))) := by
  rw [Distribution.lineDerivOp_apply_apply,map_neg]

variable (N : NormalMetric a b Λ) (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ)

theorem box_add (T U : 𝓓'(O, F)) : N.box hO (T + U) = N.box hO T + N.box hO U := by
  ext φ
  change N.box hO (T + U) φ = N.box hO T φ + N.box hO U φ
  simp only [N.box_apply]
  rfl

theorem box_csmul (c : ℂ) (T : 𝓓'(O, ℂ)) : N.box hO (c • T) = c • N.box hO T := by
  ext φ
  change N.box hO (c • T) φ = c • N.box hO T φ
  simp only [N.box_apply]
  rfl

theorem deriv_add (v : Point 3) (T U : 𝓓'(O, F)) :
    (∂_{v} (T + U) : 𝓓'(O, F)) = (∂_{v} T : 𝓓'(O, F)) + (∂_{v} U : 𝓓'(O, F)) := by
  ext φ
  change (∂_{v} (T + U) : 𝓓'(O, F)) φ = (∂_{v} T : 𝓓'(O, F)) φ + (∂_{v} U : 𝓓'(O, F)) φ
  simp only [deriv_apply]
  rfl

theorem deriv_csmul (v : Point 3) (c : ℂ) (T : 𝓓'(O, ℂ)) :
    (∂_{v} (c • T) : 𝓓'(O, ℂ)) = c • (∂_{v} T : 𝓓'(O, ℂ)) := by
  ext φ
  change (∂_{v} (c • T) : 𝓓'(O, ℂ)) φ = c • (∂_{v} T : 𝓓'(O, ℂ)) φ
  simp only [deriv_apply]
  rfl

end Operators

section Classes

variable {η : Ioc (0:ℝ) 1}

/-- A class in the source space is determined by its distribution. -/
theorem source_ext {F₁ F₂ : HomForcing a b}
    (h : stripDist a b (fun t => (F₁ t).value) = stripDist a b fun t => (F₂ t).value) :
    F₁ = F₂ := by
  refine Lp.ext ?_
  filter_upwards [ae_eq_of_stripDist (hom_source F₁) (hom_source F₂) h] with t ht using ext_ae ht

/-- A path in the homogeneous space is determined by its distribution. -/
theorem value_ext (hab : a < b) {F₁ F₂ : ℝ → HomOne} (h₁ : ContinuousOn F₁ (Icc a b))
    (h₂ : ContinuousOn F₂ (Icc a b)) (h : stripDist a b (fun t => (F₁ t).value) =
      stripDist a b fun t => (F₂ t).value) : EqOn F₁ F₂ (Icc a b) := by
  refine Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne ?_ h₁ h₂
  filter_upwards [ae_eq_of_stripDist (value_curve h₁).source (value_curve h₂).source h]
    with t ht using ext_ae ht

theorem position_continuous (hab : a ≤ b) (z : C(Icc a b, Graph η)) :
    Continuous fun t => (z (projIcc a b hab t)).position :=
  Graph.position.continuous.comp (z.continuous.comp continuous_projIcc)

theorem velocity_continuous (hab : a ≤ b) (z : C(Icc a b, Graph η)) :
    Continuous fun t => (z (projIcc a b hab t)).velocity :=
  Graph.velocity.continuous.comp (z.continuous.comp continuous_projIcc)

theorem position_curve (hab : a ≤ b) (z : C(Icc a b, Graph η)) :
    LocalCurve a b (graphPosition hab z) := value_curve (position_continuous hab z).continuousOn

theorem velocity_curve (hab : a ≤ b) (z : C(Icc a b, Graph η)) :
    LocalCurve a b (graphVelocity hab z) := value_curve (velocity_continuous hab z).continuousOn

/-- The curve `nW` for a graph path. -/
theorem lapse_curve (N : NormalMetric a b Λ) (hab : a ≤ b) (z : C(Icc a b, Graph η)) :
    LocalCurve a b fun t x => N.n (t,x) • graphVelocity hab z t x :=
  (velocity_curve hab z).smul N.smooth_n.continuousOn

theorem value_add_ae (f g : HomOne) :
    (f.value : Space → ℂ) + (g.value : Space → ℂ) =ᵐ[volume] (f + g).value :=
  (Lp.coeFn_add f.value g.value).symm

theorem value_smul_ae (c : ℂ) (f : HomOne) :
    c • (f.value : Space → ℂ) =ᵐ[volume] (c • f).value := (Lp.coeFn_smul c f.value).symm

section Paths

variable (N : NormalMetric a b Λ) (hab : a ≤ b) (z y : C(Icc a b, Graph η)) (c : ℂ) (t : ℝ)

theorem position_add : graphPosition hab z t + graphPosition hab y t =ᵐ[volume]
    graphPosition hab (z + y) t := by
  have h : graphPosition hab (z + y) t = ((z (projIcc a b hab t)).position +
      (y (projIcc a b hab t)).position).value :=
    congrArg (fun u : HomOne => (u.value : Space → ℂ)) (map_add Graph.position _ _)
  rw [h]
  exact value_add_ae _ _

theorem position_smul : c • graphPosition hab z t =ᵐ[volume] graphPosition hab (c • z) t := by
  have h : graphPosition hab (c • z) t = (c • (z (projIcc a b hab t)).position).value :=
    congrArg (fun u : HomOne => (u.value : Space → ℂ)) (map_smul Graph.position c _)
  rw [h]
  exact value_smul_ae _ _

theorem velocity_add : graphVelocity hab z t + graphVelocity hab y t =ᵐ[volume]
    graphVelocity hab (z + y) t := by
  have h : graphVelocity hab (z + y) t = ((z (projIcc a b hab t)).velocity +
      (y (projIcc a b hab t)).velocity).value :=
    congrArg (fun u : HomOne => (u.value : Space → ℂ)) (map_add Graph.velocity _ _)
  rw [h]
  exact value_add_ae _ _

theorem velocity_smul : c • graphVelocity hab z t =ᵐ[volume] graphVelocity hab (c • z) t := by
  have h : graphVelocity hab (c • z) t = (c • (z (projIcc a b hab t)).velocity).value :=
    congrArg (fun u : HomOne => (u.value : Space → ℂ)) (map_smul Graph.velocity c _)
  rw [h]
  exact value_smul_ae _ _

theorem lapse_add : (fun x => N.n (t,x) • graphVelocity hab z t x) +
    (fun x => N.n (t,x) • graphVelocity hab y t x) =ᵐ[volume]
      fun x => N.n (t,x) • graphVelocity hab (z + y) t x := by
  filter_upwards [velocity_add hab z y t] with x hx
  rw [← hx,Pi.add_apply,Pi.add_apply,smul_add]

theorem lapse_smul : (c • fun x => N.n (t,x) • graphVelocity hab z t x) =ᵐ[volume]
    fun x => N.n (t,x) • graphVelocity hab (c • z) t x := by
  filter_upwards [velocity_smul hab z c t] with x hx
  rw [← hx,Pi.smul_apply,Pi.smul_apply,smul_comm]

end Paths

theorem source_add (F K : HomForcing a b) : ∀ᵐ t ∂stripTime a b,
    ((F t).value : Space → ℂ) + ((K t).value : Space → ℂ) =ᵐ[volume] ((F + K) t).value := by
  filter_upwards [Lp.coeFn_add F K] with t ht
  rw [ht]
  exact value_add_ae _ _

theorem source_smul (c : ℂ) (F : HomForcing a b) : ∀ᵐ t ∂stripTime a b,
    c • ((F t).value : Space → ℂ) =ᵐ[volume] ((c • F) t).value := by
  filter_upwards [Lp.coeFn_smul c F] with t ht
  rw [ht]
  exact value_smul_ae _ _

/-- A graph path is determined by the distributions of its position and of its weak time
derivative. -/
theorem graph_ext (N : NormalMetric a b Λ) {z₁ z₂ : C(Icc a b, Graph η)}
    (h : stripDist a b (graphPosition N.lt.le z₁) = stripDist a b (graphPosition N.lt.le z₂))
    (h' : stripDist a b (fun t x => N.n (t,x) • graphVelocity N.lt.le z₁ t x) =
      stripDist a b fun t x => N.n (t,x) • graphVelocity N.lt.le z₂ t x) : z₁ = z₂ := by
  have h₁ := value_ext N.lt (position_continuous N.lt.le z₁).continuousOn
    (position_continuous N.lt.le z₂).continuousOn h
  have h₂ : EqOn (fun t => (z₁ (projIcc a b N.lt.le t)).velocity)
      (fun t => (z₂ (projIcc a b N.lt.le t)).velocity) (Icc a b) := by
    refine Measure.eqOn_Icc_of_ae_eq (μ := volume) N.lt.ne ?_
      (velocity_continuous N.lt.le z₁).continuousOn (velocity_continuous N.lt.le z₂).continuousOn
    filter_upwards [ae_eq_of_stripDist (lapse_curve N N.lt.le z₁).source
      (lapse_curve N N.lt.le z₂).source h',ae_restrict_mem measurableSet_Icc] with t ht hm
    refine ext_ae ?_
    filter_upwards [ht] with x hx
    exact smul_right_injective ℂ (N.n_pos (p := (t,x)) ⟨hm,mem_univ _⟩).ne' hx
  refine ContinuousMap.ext fun t => ?_
  have k₁ := h₁ t.2
  have k₂ := h₂ t.2
  simp only [projIcc_val] at k₁ k₂
  exact Graph.ext k₁ k₂

end Classes

end Curvature.ProductSlab.Impulse
