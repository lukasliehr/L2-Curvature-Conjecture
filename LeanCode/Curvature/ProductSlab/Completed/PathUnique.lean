import Curvature.ProductSlab.Completed.CurveUnique

/-!
# Uniqueness of completed waves and comparison with a classical wave

Lemma `st:fd160-1:path-unique` and Lemma `st:fd149-1:agreement`. By the Sobolev inequality on balls
a continuous path in the first or in the second completion has continuous positions, position
gradients and velocities in `L²(B)` for each ball B, so it is a wave curve once `∂_tφ = nW`.
Two such waves with equal sources and equal pairs at one time agree at all times. On a relative
cone one of them may be a classical wave. A classical solution on the closed strip with the same
data and almost everywhere the same source slices agrees with the path at every time.
-/

open Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
open scoped Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Square Energy Graph gradientL gradientL_apply entry entry_ae
  ofFunction ofFunction_apply weakDeriv_iff)
open _root_.Curvature.Sobolev (axis Gradient)
open Wave (cone)
open Wave.Normal

variable {a b s ε l R c Λ : ℝ} {x₀ : Space}

section Curves

/-- A curve whose restrictions to balls are continuous in the `L²` classes. -/
theorem LocalCurve.of_lp {u : ℝ → Space → ℂ} (hj : ∃ f, Joint a b u f)
    (h : ∀ r : ℝ, ∃ g : ℝ → Lp ℂ 2 ((volume : Measure Space).restrict (ball 0 r)),
      ContinuousOn g (Icc a b) ∧ ∀ t ∈ Icc a b, g t =ᵐ[volume.restrict (ball 0 r)] u t) :
    LocalCurve a b u := by
  refine ⟨hj,fun t ht r => ?_,fun r t₀ ht₀ => ?_⟩
  · obtain ⟨g,-,hg⟩ := h r
    exact (Lp.memLp (g t)).ae_eq (hg t ht)
  · obtain ⟨g,hc,hg⟩ := h r
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hc t₀ ht₀)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact eLpNorm_congr_ae ((hg t ht).sub (hg t₀ ht₀))

/-- Continuous paths of square integrable classes. -/
theorem square_curve {F : ℝ → Square ℂ} (hF : ContinuousOn F (Icc a b)) :
    LocalCurve a b fun t => F t :=
  .of_lp (joint_square (hF.aestronglyMeasurable measurableSet_Icc)) fun r =>
    ⟨fun t => squareLocal (ball 0 r) (F t),(squareLocal (ball 0 r)).continuous.comp_continuousOn hF,
      fun t _ => squareLocal_ae (F t)⟩

/-- Continuous paths of positions in `Ḣ¹`. -/
theorem value_curve {F : ℝ → HomOne} (hF : ContinuousOn F (Icc a b)) :
    LocalCurve a b fun t => (F t).value := by
  refine .of_lp (joint_value (hF.aestronglyMeasurable measurableSet_Icc)) fun r => ?_
  haveI : IsFiniteMeasure ((volume : Measure Space).restrict (ball 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ⟨fun t => homLocal (ball 0 r) (F t),(homLocal (ball 0 r)).continuous.comp_continuousOn hF,
    fun t _ => homLocal_ae (F t)⟩

/-- The gradients of a continuous path of positions are its spatial partials on the strip. -/
theorem gradient_curve {F : ℝ → HomOne} (hF : ContinuousOn F (Icc a b)) (i : Fin 3) :
    LocalCurve a b (fun t x => (F t).gradient x i) ∧
      (∂_{direction (d := 3) i.succ} (stripDist a b fun t => (F t).value) :
        𝓓'(openStrip a b, ℂ)) = stripDist a b fun t x => (F t).gradient x i := by
  have hm := hF.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hg : LocalCurve a b fun t x => (F t).gradient x i := by
    have hc : ContinuousOn (fun t => entry ℂ i (gradientL (F t))) (Icc a b) :=
      (entry ℂ i).continuous.comp_continuousOn (gradientL.continuous.comp_continuousOn hF)
    refine (square_curve hc).congr fun t _ => ?_
    filter_upwards [entry_ae i (gradientL (F t))] with x hx
    rw [hx,gradientL_apply]
  refine ⟨hg,?_⟩
  obtain ⟨f,hf⟩ := joint_value hm
  obtain ⟨P,hP⟩ := joint_gradient hm
  have hP' : Joint a b (fun t x => (F t).gradient x i) fun z => P z i := by
    refine ⟨(EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable.comp hP.measurable,?_⟩
    filter_upwards [hP.slices] with t ht
    filter_upwards [ht] with x hx
    rw [hx]
  have hL : MemLp F 2 (stripTime a b) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    refine MemLp.of_bound hm C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hC t ht
  have hw := Joint.weak hL hf hP i
  rw [stripDist_eq hf ((value_curve hF).locally hf),stripDist_eq hP' (hg.locally hP')]
  exact (weakDeriv_iff hw.1 hw.2 _).mp hw

variable (N : NormalMetric a b Λ)

/-- Paths in the first completion with `∂_tφ = nW`. -/
theorem energy_waveCurve {φ : ℝ → HomOne} {W : ℝ → Square ℂ} (hφ : ContinuousOn φ (Icc a b))
    (hW : ContinuousOn W (Icc a b)) (h : (∂_{direction (d := 3) 0}
      (stripDist a b fun t => (φ t).value) : 𝓓'(openStrip a b, ℂ)) =
        stripDist a b fun t x => N.n (t,x) • W t x) :
    WaveCurve N (fun t => (φ t).value) fun t => W t :=
  ⟨value_curve hφ,square_curve hW,h,fun i => ⟨_,gradient_curve hφ i⟩⟩

/-- Paths in the second completion with `∂_tφ = nW`. -/
theorem graph_waveCurve {φ W : ℝ → HomOne} (hφ : ContinuousOn φ (Icc a b))
    (hW : ContinuousOn W (Icc a b)) (h : (∂_{direction (d := 3) 0}
      (stripDist a b fun t => (φ t).value) : 𝓓'(openStrip a b, ℂ)) =
        stripDist a b fun t x => N.n (t,x) • (W t).value x) :
    WaveCurve N (fun t => (φ t).value) fun t => (W t).value :=
  ⟨value_curve hφ,value_curve hW,h,fun i => ⟨_,gradient_curve hφ i⟩⟩

end Curves

/-- The pair `(φ,W)` is a continuous path in the first or in the second completion, as local
classes at every time of `[a,b]`. -/
inductive CauchyPath (a b : ℝ) (η : Ioc (0:ℝ) 1) (φ W : ℝ → Space → ℂ) : Prop
  | energy (z : C(Icc a b, Energy)) (hφ : ∀ t : Icc a b, φ t =ᵐ[volume] (z t).fst.value)
      (hW : ∀ t : Icc a b, W t =ᵐ[volume] (z t).snd)
  | graph (z : C(Icc a b, Graph η)) (hφ : ∀ t : Icc a b, φ t =ᵐ[volume] (z t).position.value)
      (hW : ∀ t : Icc a b, W t =ᵐ[volume] (z t).velocity.value)

section Paths

variable {N : NormalMetric a b Λ} {η η' : Ioc (0:ℝ) 1} {φ φ₁ φ₂ W W₁ W₂ F : ℝ → Space → ℂ}

theorem strip_congr {u v : ℝ → Space → ℂ} (hu : LocalCurve a b u)
    (h : ∀ t ∈ Icc a b, u t =ᵐ[volume] v t) : stripDist a b u = stripDist a b v := by
  obtain ⟨f,hf⟩ := hu.joint
  refine stripDist_congr hf (hu.locally hf) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h t ht

/-- A wave curve may be changed on null sets of each slice. -/
theorem WaveCurve.congr (h : WaveCurve N φ₁ W₁) (hφ : ∀ t ∈ Icc a b, φ₁ t =ᵐ[volume] φ₂ t)
    (hW : ∀ t ∈ Icc a b, W₁ t =ᵐ[volume] W₂ t) : WaveCurve N φ₂ W₂ := by
  have hn (t : ℝ) (ht : t ∈ Icc a b) : (fun x => N.n (t,x) • W₁ t x) =ᵐ[volume]
      fun x => N.n (t,x) • W₂ t x := by
    filter_upwards [hW t ht] with x hx
    rw [hx]
  refine ⟨h.position.congr hφ,h.velocity.congr hW,?_,?_⟩
  · rw [← strip_congr h.position hφ,h.time]
    exact strip_congr (h.velocity.smul N.smooth_n.continuousOn) hn
  · rw [← strip_congr h.position hφ]
    exact h.gradient

/-- A path in either completion with `∂_tφ = nW` in distributions is a wave curve. -/
theorem CauchyPath.waveCurve (h : CauchyPath a b η φ W)
    (ht : (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W t x) : WaveCurve N φ W := by
  have hab := N.lt.le
  have hc {X : Type} [TopologicalSpace X] (z : C(Icc a b, X)) :
      ContinuousOn (fun t => z (projIcc a b hab t)) (Icc a b) :=
    (z.continuous.comp continuous_projIcc).continuousOn
  have hp {t : ℝ} (ht : t ∈ Icc a b) : projIcc a b hab t = ⟨t,ht⟩ := projIcc_of_mem hab ht
  -- the paths without the velocity identity
  have key {φ' : ℝ → HomOne} {W' : ℝ → Space → ℂ} (hφ' : ContinuousOn φ' (Icc a b))
      (hW' : LocalCurve a b W') (e₁ : ∀ t ∈ Icc a b, (φ' t).value =ᵐ[volume] φ t)
      (e₂ : ∀ t ∈ Icc a b, W' t =ᵐ[volume] W t) : WaveCurve N φ W := by
    have hw := hW'.congr e₂
    refine ⟨(value_curve hφ').congr e₁,hw,ht,fun i => ⟨_,(gradient_curve hφ' i).1,?_⟩⟩
    rw [← strip_congr (value_curve hφ') e₁]
    exact (gradient_curve hφ' i).2
  cases h with
  | energy z hφ hW =>
    refine key (φ' := fun t => (z (projIcc a b hab t)).fst)
      (W' := fun t => (z (projIcc a b hab t)).snd) ?_ (square_curve ?_) (fun t ht => ?_)
      fun t ht => ?_
    · exact (WithLp.fstL 1 ℂ HomOne (Square ℂ)).continuous.comp_continuousOn (hc z)
    · exact (WithLp.sndL 1 ℂ HomOne (Square ℂ)).continuous.comp_continuousOn (hc z)
    · rw [hp ht]
      exact (hφ ⟨t,ht⟩).symm
    · rw [hp ht]
      exact (hW ⟨t,ht⟩).symm
  | graph z hφ hW =>
    refine key (φ' := fun t => (z (projIcc a b hab t)).position)
      (W' := fun t => ((z (projIcc a b hab t)).velocity).value) ?_ (value_curve ?_)
      (fun t ht => ?_) fun t ht => ?_
    · exact Graph.position.continuous.comp_continuousOn (hc z)
    · exact Graph.velocity.continuous.comp_continuousOn (hc z)
    · rw [hp ht]
      exact (hφ ⟨t,ht⟩).symm
    · rw [hp ht]
      exact (hW ⟨t,ht⟩).symm

/-- Lemma `st:fd160-1:path-unique`, global part. The two paths may lie in different completions. -/
theorem path_unique (h₁ : CauchyPath a b η φ₁ W₁) (h₂ : CauchyPath a b η' φ₂ W₂)
    (ht₁ : (∂_{direction (d := 3) 0} (stripDist a b φ₁) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W₁ t x)
    (ht₂ : (∂_{direction (d := 3) 0} (stripDist a b φ₂) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W₂ t x)
    (hF : N.box strip_sub (stripDist a b φ₁) = N.box strip_sub (stripDist a b φ₂))
    (hs : s ∈ Icc a b) (hφ : φ₁ s =ᵐ[volume] φ₂ s) (hW : W₁ s =ᵐ[volume] W₂ s) :
    ∀ t ∈ Icc a b, φ₁ t =ᵐ[volume] φ₂ t ∧ W₁ t =ᵐ[volume] W₂ t :=
  (h₁.waveCurve ht₁).unique (h₂.waveCurve ht₂) hF hs hφ hW

/-- Lemma `st:fd160-1:path-unique`, local part for two paths, in the time `q = ε(t-s)`. -/
theorem path_unique_cone (h₁ : CauchyPath a b η φ₁ W₁) (h₂ : CauchyPath a b η' φ₂ W₂)
    (ht₁ : (∂_{direction (d := 3) 0} (stripDist a b φ₁) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W₁ t x)
    (ht₂ : (∂_{direction (d := 3) 0} (stripDist a b φ₂) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W₂ t x)
    (h : TimeMap 0 l a b s ε) (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c)
    (hF : pullDist h.sign (cone_to_strip (R := R) (c := c) (x₀ := x₀) h)
      (N.box strip_sub (stripDist a b φ₁)) =
        pullDist h.sign (cone_to_strip h) (N.box strip_sub (stripDist a b φ₂)))
    (hφ : φ₁ s =ᵐ[volume.restrict (ball x₀ R)] φ₂ s)
    (hW : W₁ s =ᵐ[volume.restrict (ball x₀ R)] W₂ s) : ∀ q ∈ Icc 0 l,
      φ₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] φ₂ (s + ε * q) ∧
      W₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] W₂ (s + ε * q) :=
  (h₁.waveCurve ht₁).unique_cone (h₂.waveCurve ht₂) h hc hs hF hφ hW

/-- Lemma `st:fd160-1:path-unique`, local part for a path and a classical wave which is smooth on
the relative cone up to its caps. -/
theorem path_unique_classical (h₁ : CauchyPath a b η φ W)
    (ht : (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W t x)
    (h : TimeMap 0 l a b s ε) (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c) {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ (fun q => U (tau s ε q)) (cone l R c x₀))
    (hF : pullDist h.sign (cone_to_strip h) (N.box strip_sub (stripDist a b φ)) =
      ofFunction volume (coneInterior l R c x₀) ((N.pull h).wave fun q => U (tau s ε q)))
    (hφ : φ s =ᵐ[volume.restrict (ball x₀ R)] fun x => U (s,x))
    (hW : W s =ᵐ[volume.restrict (ball x₀ R)] coneVelocity N l s ε U s) : ∀ q ∈ Icc 0 l,
      φ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] (fun x => U (s + ε * q,x)) ∧
      W (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] coneVelocity N l s ε U (s + ε * q) :=
  (h₁.waveCurve ht).unique_classical h hc hs hU hF hφ hW

/-- Lemma `st:fd149-1:agreement`, from any time s of the interval. The source F is any curve with
the given slices almost everywhere in time. -/
theorem classical_agreement (h : CauchyPath a b η φ W)
    (ht : (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b fun t x => N.n (t,x) • W t x)
    (hF : N.box strip_sub (stripDist a b φ) = stripDist a b F) {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ U (strip a b)) (hs : s ∈ Icc a b)
    (hφ : φ s =ᵐ[volume] fun x => U (s,x))
    (hW : W s =ᵐ[volume] fun x => (N.n (s,x))⁻¹ • timeD a b U (s,x))
    (he : ∀ᵐ t ∂stripTime a b, (fun x => N.wave U (t,x)) =ᵐ[volume] F t) :
    (∀ t ∈ Icc a b, φ t =ᵐ[volume] (fun x => U (t,x)) ∧
      W t =ᵐ[volume] fun x => (N.n (t,x))⁻¹ • timeD a b U (t,x)) ∧
    stripDist a b φ = ofFunction volume (openStrip a b) U := by
  obtain ⟨hU₁,hU₂⟩ := smooth_waveCurve N hU
  have hw := LocalCurve.of_continuous (N.strip_wave_smooth hU).continuousOn
  obtain ⟨f,hf⟩ := hw.joint
  have hc := (h.waveCurve ht).unique hU₁
    (by rw [hF,hU₂,stripDist_congr hf (hw.locally hf) he]) hs hφ hW
  refine ⟨hc,?_⟩
  rw [strip_congr (h.waveCurve ht).position fun t ht => (hc t ht).1,
    stripDist_continuous hU.continuousOn]

end Paths
end Curvature.ProductSlab
