import Curvature.ProductSlab.Completed.CurveCones

/-!
# Uniqueness of distributional waves with local Cauchy curves

For `st:fd160-1:path-unique`. A pair `(φ,W)` of local curves with `∂_tφ = nW` and with spatial
partials given by local curves is compared on relative cones in either time direction. On a cone
either pair may also be the classical one of a function which is smooth up to the caps of the cone.
Exhausting space by cones with the speed `√Λ` gives uniqueness on every slice.
-/

open Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (ofFunction ofFunction_apply)
open Wave (cone mem_cone_iff)
open Wave.Normal

variable {a b s ε l R c Λ : ℝ} {x₀ : Space}

/-- Cauchy data on a relative cone in the time `q = ε(t-s)`: the distribution T of the position on
the open cone, with continuous local `L²` slices φ of the position, `εnW` of `∂_q` and with
such slices of the spatial partials. -/
structure ConeData (N : NormalMetric a b Λ) (h : TimeMap 0 l a b s ε) (R c : ℝ) (x₀ : Space)
    (φ W : ℝ → Space → ℂ) (T : 𝓓'(coneInterior l R c x₀, ℂ)) : Prop where
  position : ∃ u : ConeField l R c x₀ ℂ, u.Represents T ∧ ∀ q : Icc 0 l,
    u.slice q =ᵐ[volume.restrict (coneSlice l R c x₀ q)] φ (s + ε * q)
  velocity : ∃ p : ConeField l R c x₀ ℂ,
    p.Represents (∂_{direction (d := 3) 0} T : 𝓓'(coneInterior l R c x₀, ℂ)) ∧ ∀ q : Icc 0 l,
      p.slice q =ᵐ[volume.restrict (coneSlice l R c x₀ q)]
        fun x => (ε * N.n (s + ε * q,x)) • W (s + ε * q) x
  gradient : ∀ i : Fin 3, ∃ X : ConeField l R c x₀ ℂ,
    X.Represents (∂_{direction (d := 3) i.succ} T : 𝓓'(coneInterior l R c x₀, ℂ))

/-- The bound `n√(g^{ij}ω_iω_j) ≤ √Λ` for unit covectors. -/
theorem covector_speed (N : NormalMetric a b Λ) {p : ℝ × Space} (hp : p ∈ strip a b) (w : Space)
    (hw : ‖w‖ = 1) : N.n p * √(w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp) ≤ √Λ := by
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (N.lapse hp).2).trans (Real.sqrt_le_sqrt ?_)
  simpa [hw] using (N.inverse_bounds hp w).2

section Compare

variable {N : NormalMetric a b Λ} {h : TimeMap 0 l a b s ε} {φ₁ φ₂ W₁ W₂ : ℝ → Space → ℂ}
  {T₁ T₂ : 𝓓'(coneInterior l R c x₀, ℂ)}

/-- Two Cauchy data on a cone with equal sources and equal base pairs agree on every slice. -/
theorem ConeData.unique (h₁ : ConeData N h R c x₀ φ₁ W₁ T₁) (h₂ : ConeData N h R c x₀ φ₂ W₂ T₂)
    (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c)
    (hT : (N.pull h).box interior_sub T₁ = (N.pull h).box interior_sub T₂)
    (hφ : φ₁ s =ᵐ[volume.restrict (ball x₀ R)] φ₂ s)
    (hW : W₁ s =ᵐ[volume.restrict (ball x₀ R)] W₂ s) :
    T₁ = T₂ ∧ ∀ q ∈ Icc 0 l,
      φ₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] φ₂ (s + ε * q) ∧
      W₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] W₂ (s + ε * q) := by
  obtain ⟨u₁,hu₁,su₁⟩ := h₁.position
  obtain ⟨u₂,hu₂,su₂⟩ := h₂.position
  obtain ⟨p₁,hp₁,sp₁⟩ := h₁.velocity
  obtain ⟨p₂,hp₂,sp₂⟩ := h₂.velocity
  choose X₁ hX₁ using h₁.gradient
  choose X₂ hX₂ using h₂.gradient
  have h0 : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl,h.lt.le⟩
  have hb : coneSlice l R c x₀ 0 = ball x₀ R := by rw [coneSlice_eq h0,mul_zero,sub_zero]
  have hz : s + ε * 0 = s := by ring
  obtain ⟨hT₀,hq⟩ := N.cones_unique h hc hs hT hu₁ hu₂ hp₁ hp₂ hX₁ hX₂ (AEEqFun.ext (by
      refine (su₁ ⟨0,h0⟩).trans (EventuallyEq.trans ?_ (su₂ ⟨0,h0⟩).symm)
      change φ₁ (s + ε * 0) =ᵐ[volume.restrict (coneSlice l R c x₀ 0)] φ₂ (s + ε * 0)
      rw [hz,hb]
      exact hφ)) (AEEqFun.ext (by
      refine (sp₁ ⟨0,h0⟩).trans (EventuallyEq.trans ?_ (sp₂ ⟨0,h0⟩).symm)
      change (fun x => (ε * N.n (s + ε * 0,x)) • W₁ (s + ε * 0) x)
        =ᵐ[volume.restrict (coneSlice l R c x₀ 0)] fun x => (ε * N.n (s + ε * 0,x)) •
          W₂ (s + ε * 0) x
      rw [hz,hb]
      filter_upwards [hW] with x hx
      rw [hx]))
  refine ⟨hT₀,fun q hq' => ?_⟩
  obtain ⟨e₁,e₂,-⟩ := hq ⟨q,hq'⟩
  refine ⟨(su₁ ⟨q,hq'⟩).symm.trans ((AEEqFun.ext_iff.mp e₁).trans (su₂ ⟨q,hq'⟩)),?_⟩
  filter_upwards [(sp₁ ⟨q,hq'⟩).symm.trans ((AEEqFun.ext_iff.mp e₂).trans (sp₂ ⟨q,hq'⟩))] with x hx
  have hn : ε * N.n (s + ε * q,x) ≠ 0 := by
    refine mul_ne_zero (fun h₀ => ?_) (N.n_pos ⟨h.maps q hq',mem_univ _⟩).ne'
    have := h.sign
    rw [h₀,zero_mul] at this
    exact zero_ne_one this
  exact smul_right_injective ℂ hn hx

end Compare

/-- A distributional wave curve: local curves φ and W with `∂_tφ = nW` on the open strip, whose
spatial partials are local curves. -/
structure WaveCurve (N : NormalMetric a b Λ) (φ W : ℝ → Space → ℂ) : Prop where
  position : LocalCurve a b φ
  velocity : LocalCurve a b W
  time : (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) =
    stripDist a b fun t x => N.n (t,x) • W t x
  gradient : ∀ i : Fin 3, ∃ X, LocalCurve a b X ∧
    (∂_{direction (d := 3) i.succ} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) = stripDist a b X

/-- The open strip in the form required for the wave operator of a normal metric. -/
theorem strip_sub : (openStrip a b : Set (ℝ × Space)) ⊆ Ioo a b ×ˢ univ := subset_rfl

variable {N : NormalMetric a b Λ} {φ φ₁ φ₂ W W₁ W₂ : ℝ → Space → ℂ}

/-- A wave curve restricts to every relative cone in either time direction. -/
theorem WaveCurve.coneData (hw : WaveCurve N φ W) (h : TimeMap 0 l a b s ε) (R c : ℝ)
    (x₀ : Space) : ConeData N h R c x₀ φ W
      (pullDist h.sign (cone_to_strip h) (stripDist a b φ)) := by
  have hv : LocalCurve a b fun t x => N.n (t,x) • W t x := hw.velocity.smul N.smooth_n.continuousOn
  refine ⟨⟨hw.position.coneField h R c x₀,hw.position.represents h,hw.position.coneField_slice h⟩,
    ⟨(hv.const_smul ε).coneField h R c x₀,?_,fun q => ?_⟩,fun i => ?_⟩
  · refine ((hv.const_smul ε).represents h).congr ?_
    rw [pull_time,hw.time,hv.dist_smul,map_smul]
  · refine ((hv.const_smul ε).coneField_slice h q).trans (.of_forall fun x => ?_)
    exact smul_smul _ _ _
  · obtain ⟨X,hX,he⟩ := hw.gradient i
    exact ⟨hX.coneField h R c x₀,(hX.represents h).congr (by rw [pull_space,he])⟩

/-- The local assertion for two wave curves: if the sources agree on the open cone and the pairs
agree on its base ball, then the pairs agree on every slice of the cone. -/
theorem WaveCurve.unique_cone (h₁ : WaveCurve N φ₁ W₁) (h₂ : WaveCurve N φ₂ W₂)
    (h : TimeMap 0 l a b s ε) (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c)
    (hF : pullDist h.sign (cone_to_strip (R := R) (c := c) (x₀ := x₀) h)
      (N.box strip_sub (stripDist a b φ₁)) =
        pullDist h.sign (cone_to_strip h) (N.box strip_sub (stripDist a b φ₂)))
    (hφ : φ₁ s =ᵐ[volume.restrict (ball x₀ R)] φ₂ s)
    (hW : W₁ s =ᵐ[volume.restrict (ball x₀ R)] W₂ s) : ∀ q ∈ Icc 0 l,
      φ₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] φ₂ (s + ε * q) ∧
      W₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] W₂ (s + ε * q) :=
  ((h₁.coneData h R c x₀).unique (h₂.coneData h R c x₀) hc hs
    (by rw [N.pull_box h strip_sub,N.pull_box h strip_sub,hF]) hφ hW).2

/-- Global uniqueness of wave curves from any time. -/
theorem WaveCurve.unique (h₁ : WaveCurve N φ₁ W₁) (h₂ : WaveCurve N φ₂ W₂)
    (hF : N.box strip_sub (stripDist a b φ₁) = N.box strip_sub (stripDist a b φ₂))
    (hs : s ∈ Icc a b) (hφ : φ₁ s =ᵐ[volume] φ₂ s) (hW : W₁ s =ᵐ[volume] W₂ s) :
    ∀ t ∈ Icc a b, φ₁ t =ᵐ[volume] φ₂ t ∧ W₁ t =ᵐ[volume] W₂ t := by
  have hΛ : 0 < √Λ := Real.sqrt_pos.mpr N.pos
  have hglue {f g : Space → ℂ} (h : ∀ n : ℕ, f =ᵐ[volume.restrict (ball (0 : Space) n)] g) :
      f =ᵐ[volume] g := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Space)),← iUnion_ball_nat (0 : Space)]
    exact (ae_restrict_iUnion_iff _ _).mpr h
  have key {l ε : ℝ} (h : TimeMap 0 l a b s ε) {q : ℝ} (hq : q ∈ Icc 0 l) :
      φ₁ (s + ε * q) =ᵐ[volume] φ₂ (s + ε * q) ∧ W₁ (s + ε * q) =ᵐ[volume] W₂ (s + ε * q) := by
    have hn (n : ℕ) := h₁.unique_cone h₂ h (R := n + √Λ * l) (c := √Λ) (x₀ := 0) hΛ
      (fun p hp w hw => covector_speed N ⟨h.maps _ hp.1,mem_univ _⟩ w hw) (by rw [hF])
      (ae_restrict_of_ae hφ) (ae_restrict_of_ae hW) q hq
    have hsub (n : ℕ) : ball (0 : Space) n ⊆ coneSlice l (n + √Λ * l) √Λ 0 q := by
      rw [coneSlice_eq hq]
      refine ball_subset_ball ?_
      have := mul_le_mul_of_nonneg_left hq.2 hΛ.le
      linarith
    exact ⟨hglue fun n => ae_mono (Measure.restrict_mono_set _ (hsub n)) (hn n).1,
      hglue fun n => ae_mono (Measure.restrict_mono_set _ (hsub n)) (hn n).2⟩
  intro t ht
  rcases lt_trichotomy s t with h | rfl | h
  · have h' : TimeMap 0 (b - s) a b s 1 := ⟨by linarith [ht.2],one_mul 1,fun q hq =>
      ⟨by linarith [hq.1,hs.1],by linarith [hq.2]⟩⟩
    simpa using key h' (q := t - s) ⟨by linarith,by linarith [ht.2]⟩
  · exact ⟨hφ,hW⟩
  · have h' : TimeMap 0 (s - a) a b s (-1) := ⟨by linarith [ht.1],by norm_num,fun q hq =>
      ⟨by linarith [hq.2],by linarith [hq.1,hs.2]⟩⟩
    simpa using key h' (q := s - t) ⟨by linarith,by linarith [ht.1]⟩

section Classical

variable (N)

/-- The velocity `n⁻¹∂_t` of a function on a relative cone, through the derivative in the time q
within the cone. -/
def coneVelocity (l s ε : ℝ) (U : ℝ × Space → ℂ) (t : ℝ) (x : Space) : ℂ :=
  (N.n (t,x))⁻¹ • ε • timeD 0 l (fun q => U (tau s ε q)) (tau (-(ε * s)) ε (t,x))

variable {U : ℝ × Space → ℂ}

theorem cone_part : cone l R c x₀ = part 0 l {p : ℝ × Space | ‖p.2 - x₀‖ < R - c * p.1} :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1,mem_univ _⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem cone_open : IsOpen {p : ℝ × Space | ‖p.2 - x₀‖ < R - c * p.1} :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- A classical function on a relative cone, smooth up to the caps, gives Cauchy data with its
classical velocity, and its source is the classical one. -/
theorem classical_coneData (h : TimeMap 0 l a b s ε)
    (hU : ContDiffOn ℝ ∞ (fun q => U (tau s ε q)) (cone l R c x₀)) :
    ConeData N h R c x₀ (fun t x => U (t,x)) (coneVelocity N l s ε U)
      (ofFunction volume (coneInterior l R c x₀) fun q => U (tau s ε q)) ∧
    (N.pull h).box interior_sub (ofFunction volume (coneInterior l R c x₀)
      fun q => U (tau s ε q)) = ofFunction volume (coneInterior l R c x₀)
        ((N.pull h).wave fun q => U (tau s ε q)) := by
  set w : ℝ × Space → ℂ := fun q => U (tau s ε q)
  have hi : ContDiffOn ℝ ∞ w (coneInterior l R c x₀) := hU.mono fun p hp => hp.1
  have ht : ContinuousOn (timeD 0 l w) (cone l R c x₀) := by
    rw [cone_part] at hU ⊢
    exact (smooth_timeD h.lt cone_open hU).continuousOn
  have hx (i : Fin 3) : ContinuousOn (Wave.dx w i) (cone l R c x₀) := by
    rw [cone_part] at hU ⊢
    exact (smooth_dx h.lt cone_open hU i).continuousOn
  refine ⟨⟨⟨continuousField hU.continuousOn,continuousField_represents _,continuousField_slice _⟩,
    ⟨continuousField ht,?_,fun q => ?_⟩,fun i => ⟨continuousField (hx i),?_⟩⟩,
    (N.pull h).box_ofFunction interior_sub hi⟩
  · exact (continuousField_represents ht).congr (NormalMetric.weak_time interior_sub hi).symm
  · refine (continuousField_slice ht q).trans (.of_forall fun x => ?_)
    have hn := (N.n_pos (show ((s + ε * q,x) : ℝ × Space) ∈ strip a b from
      ⟨h.maps q q.2,mem_univ _⟩)).ne'
    change _ = (ε * N.n (s + ε * q,x)) • (N.n (s + ε * q,x))⁻¹ • ε •
      timeD 0 l w (tau (-(ε * s)) ε (tau s ε (((q:ℝ),x) : ℝ × Space)))
    rw [tau_inv' h.sign,smul_smul,smul_smul,mul_assoc ε,mul_inv_cancel₀ hn,mul_one,h.sign,one_smul]
  · exact (continuousField_represents (hx i)).congr (NormalMetric.weak_dx interior_sub hi i).symm

end Classical

/-- The local assertion with a classical wave: a wave curve and a function which is smooth on the
relative cone up to its caps, with equal sources on the open cone and equal pairs on the base ball,
agree on every slice. -/
theorem WaveCurve.unique_classical (h₁ : WaveCurve N φ W) (h : TimeMap 0 l a b s ε) (hc : 0 < c)
    (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c) {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ (fun q => U (tau s ε q)) (cone l R c x₀))
    (hF : pullDist h.sign (cone_to_strip h) (N.box strip_sub (stripDist a b φ)) =
      ofFunction volume (coneInterior l R c x₀) ((N.pull h).wave fun q => U (tau s ε q)))
    (hφ : φ s =ᵐ[volume.restrict (ball x₀ R)] fun x => U (s,x))
    (hW : W s =ᵐ[volume.restrict (ball x₀ R)] coneVelocity N l s ε U s) : ∀ q ∈ Icc 0 l,
      φ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] (fun x => U (s + ε * q,x)) ∧
      W (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] coneVelocity N l s ε U (s + ε * q) :=
  ((h₁.coneData h R c x₀).unique (classical_coneData N h hU).1 hc hs (by
    rw [N.pull_box h strip_sub,hF,(classical_coneData N h hU).2]) hφ hW).2

/-- A smooth function on the closed strip is a wave curve with its classical source. -/
theorem smooth_waveCurve (N : NormalMetric a b Λ) {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ U (strip a b)) :
    WaveCurve N (fun t x => U (t,x)) (fun t x => (N.n (t,x))⁻¹ • timeD a b U (t,x)) ∧
      N.box strip_sub (stripDist a b fun t x => U (t,x)) =
        stripDist a b fun t x => N.wave U (t,x) := by
  have hU' : ContDiffOn ℝ ∞ U (part a b univ) := hU.mono inter_subset_left
  have hp : strip a b ⊆ part a b (univ : Set (ℝ × Space)) := fun p hp => ⟨hp,mem_univ _⟩
  have ht : ContDiffOn ℝ ∞ (timeD a b U) (strip a b) :=
    (smooth_timeD N.lt isOpen_univ hU').mono hp
  have hx (i : Fin 3) : ContDiffOn ℝ ∞ (Wave.dx U i) (strip a b) :=
    (smooth_dx N.lt isOpen_univ hU' i).mono hp
  have hi : ContDiffOn ℝ ∞ U (openStrip a b) := hU.mono openStrip_subset
  have hv : ContinuousOn (fun p => (N.n p)⁻¹ • timeD a b U p) (strip a b) :=
    (N.smooth_n.continuousOn.inv₀ fun p hp => (N.n_pos hp).ne').smul ht.continuousOn
  have hu := LocalCurve.of_continuous hU.continuousOn
  have hw := LocalCurve.of_continuous ht.continuousOn
  refine ⟨⟨hu,LocalCurve.of_continuous hv,?_,fun i => ⟨_,LocalCurve.of_continuous
    (hx i).continuousOn,?_⟩⟩,?_⟩
  · rw [stripDist_continuous hU.continuousOn,NormalMetric.weak_time strip_sub hi,
      ← stripDist_continuous ht.continuousOn]
    obtain ⟨f,hf⟩ := hw.joint
    refine stripDist_congr hf (hw.locally hf) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
    refine .of_forall fun x => (smul_inv_smul₀ ?_ _).symm
    exact (N.n_pos (show (t,x) ∈ strip a b from ⟨ht',mem_univ _⟩)).ne'
  · rw [stripDist_continuous hU.continuousOn,NormalMetric.weak_dx strip_sub hi,
      ← stripDist_continuous (hx i).continuousOn]
  · rw [stripDist_continuous hU.continuousOn,N.box_ofFunction strip_sub hi,
      ← stripDist_continuous (N.strip_wave_smooth hU).continuousOn]

end Curvature.ProductSlab
