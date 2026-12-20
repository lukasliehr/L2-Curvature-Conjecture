import Curvature.Extension.Ball.Series

/-!
# Smooth matching at the unit sphere

Proposition 24.6, parts (3) and (4) (`sc:extension:smooth-matching`).
The auxiliary compact profile is only used to take derivatives. The
extension itself is independent of every auxiliary choice.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {δ : ℝ}

private theorem compact_profile (hd : 0 < δ) (hg : ContDiff ℝ ∞ g) :
    ∃ H : X × ℝ → E, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ θ : X, ‖θ‖ = 1 → ∀ t : ℝ, t ≤ 0 → H (θ, t) = profile δ g θ t := by
  obtain ⟨χ, hc, _, hone, hk, _, _⟩ := Einstein.compact_cutoff
    ((isCompact_sphere (0 : X) 1).prod (isCompact_Icc (a := -δ) (b := 0)))
    isOpen_univ (subset_univ _)
  let P (p : X × ℝ) := profile δ g p.1 p.2
  have hp : ContDiff ℝ ∞ P := ((cutoff_smooth δ).comp contDiff_snd).smul
    (hg.comp ((contDiff_const.add contDiff_snd).smul contDiff_fst))
  refine ⟨χ • P, hc.smul hp, hk.smul_right, fun θ hθ t ht => ?_⟩
  change χ (θ, t) • profile δ g θ t = profile δ g θ t
  rcases le_total t (-δ) with h|h
  · rw [profile_zero hd g θ h, smul_zero]
  · have hm : θ ∈ sphere (0 : X) 1 := by simpa [mem_sphere] using hθ
    rw [hone.self_of_nhdsSet (θ,t) ⟨hm,h,ht⟩, one_smul]

private theorem join_eq_extend (hd : 0 < δ) (g : X → E) {H : X × ℝ → E}
    (hH : ∀ θ : X, ‖θ‖ = 1 → ∀ t : ℝ, t ≤ 0 → H (θ, t) = profile δ g θ t)
    {x : X} (hx : x ≠ 0) (hx' : -δ / 2 ≤ ‖x‖ - 1) :
    join H (series H) (direction x, ‖x‖ - 1) = extend δ g x := by
  by_cases h : ‖x‖ ≤ 1
  · have ht := sub_nonpos.mpr h
    rw [join, if_pos ht, hH _ (norm_direction hx) _ ht, profile, cutoff_one hd hx',
      one_smul, radial_direction hx, extend, if_pos h]
  · have ht := sub_pos.mpr (not_le.mp h)
    rw [join, if_neg ht.not_ge, extend, if_neg h]
    refine tsum_congr fun k => ?_
    have h' : b k * (‖x‖ - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by rw [b_eq]; exact neg_nonpos.mpr (by positivity)) ht.le
    change a k • H (direction x, b k * (‖x‖ - 1)) = _
    rw [hH _ (norm_direction hx) _ h']
    rfl

variable [CompleteSpace E]

theorem smooth_extend (hd : 0 < δ) (hd' : δ < 1 / 4) (hf : SmoothData f) :
    ContDiff ℝ ∞ (extend δ f) := by
  obtain ⟨g, hg, _, he⟩ := hf.global
  rw [extend_congr hd hd' he]
  obtain ⟨H, hH, hs, hP⟩ := compact_profile hd hg
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge ‖x‖ 1 with hx|hx
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact if_pos (show ‖y‖ < 1 from hy).le
  have h₀ : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc : ContDiffAt ℝ ∞ (fun y : X => (direction y, ‖y‖ - 1)) x :=
    (smooth_direction h₀).prodMk ((contDiffAt_id.norm ℝ h₀).sub contDiffAt_const)
  apply ((smooth_reflection hH hs).contDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (show 1 - δ / 2 < ‖x‖ by linarith))] with y hy
  have hy' : 1 - δ / 2 < ‖y‖ := hy
  exact (join_eq_extend hd g hP (norm_pos_iff.mp (by linarith : 0 < ‖y‖)) (by linarith)).symm

omit [CompleteSpace E] in
theorem compact_extend (hd : 0 < δ) (f : X → E) : HasCompactSupport (extend δ f) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (extend_support hd f)

theorem extend_jets (hd : 0 < δ) (hd' : δ < 1 / 4)
    {U : Set X} (ho : IsOpen U) (hu : closedBall 0 1 ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (he : EqOn f g (closedBall 0 1)) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (extend δ f)) (iteratedFDeriv ℝ m g) (closedBall 0 1) := by
  have hf : SmoothData f := ⟨U, g, ho, hu, hg, he⟩
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have h : EqOn (iteratedFDeriv ℝ m (extend δ f)) (iteratedFDeriv ℝ m g) (ball 0 1) := by
    intro x hx
    have h' : extend δ f =ᶠ[𝓝 x] g :=
      by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact
          ((extend_agrees δ f).trans he) (ball_subset_closedBall hy)
    exact (h'.iteratedFDeriv ℝ m).eq_of_nhds
  exact h.of_subset_closure ((smooth_extend hd hd' hf).continuous_iteratedFDeriv hm).continuousOn
    (fun _ hx => ((hg.contDiffAt (ho.mem_nhds (hu hx))).continuousAt_iteratedFDeriv hm).continuousWithinAt)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])

def radialMap (p : X × ℝ) : X := radial (direction p.1) p.2

omit [CompleteSpace E] in
theorem smooth_radialMap {p : X × ℝ} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ radialMap p :=
  (contDiffAt_const.add contDiffAt_snd).smul ((smooth_direction hp).comp p contDiffAt_fst)

omit [CompleteSpace E] in
theorem norm_radialMap {p : X × ℝ} (hp : p.1 ≠ 0) (ht : -1 ≤ p.2) : ‖radialMap p‖ = 1 + p.2 :=
  radial_norm (norm_direction hp) ht

/-- All mixed Cartesian derivatives converge uniformly on compact sets
of spatial parameters away from the origin. The exterior expression
uses only the given data, and the interior jet is taken from any smooth
representative on a neighbourhood of the closed ball. -/
theorem mixed_matching (hd : 0 < δ) (hd' : δ < 1 / 4) {ε : ℝ} (hε : 0 < ε)
    (hg : ContDiffOn ℝ ∞ g (ball 0 (1 + ε))) (he : EqOn f g (closedBall 0 1))
    (m : ℕ) {K : Set X} (hk : IsCompact K) (hk' : ∀ x ∈ K, x ≠ 0) :
    TendstoUniformlyOn (fun t x => iteratedFDeriv ℝ m
      (fun p : X × ℝ => reflected δ f (direction p.1) p.2 - g (radialMap p)) (x, t))
      (fun _ => 0) (𝓝[>] (0:ℝ)) K := by
  let D := fun p : X × ℝ => extend δ f (radialMap p) - g (radialMap p)
  let A := iteratedFDeriv ℝ m D
  have hf : SmoothData f :=
    ⟨_, g, isOpen_ball, closedBall_subset_ball (by linarith), hg, he⟩
  have hc {p : X × ℝ} (hp : p.1 ≠ 0) (ht : p.2 ∈ Ioo (-1) ε) : ContinuousAt A p := by
    have hr := smooth_radialMap hp
    have hmem : radialMap p ∈ ball (0 : X) (1 + ε) := by
      rw [mem_ball, dist_zero_right, norm_radialMap hp ht.1.le]
      exact add_lt_add_right ht.2 _
    have hD : ContDiffAt ℝ ∞ D p := ((smooth_extend hd hd' hf).contDiffAt.comp p hr).sub
      ((hg.contDiffAt (isOpen_ball.mem_nhds hmem)).comp p hr)
    exact hD.continuousAt_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hz (x : X) (hx : x ≠ 0) : A (x, 0) = 0 := by
    have ht : Tendsto (fun t => (x, t)) (𝓝[<] (0 : ℝ)) (𝓝 (x, 0)) :=
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc (p := (x, 0)) hx ⟨by norm_num, hε⟩).tendsto.comp ht) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t ht ht'
    have hD : D =ᶠ[𝓝 (x, t)] (0 : X × ℝ → E) := by
      have hm : radialMap (x, t) ∈ ball (0 : X) 1 := by
        rw [mem_ball, dist_zero_right, norm_radialMap (p := (x, t)) hx (le_of_lt ht')]
        exact add_lt_of_neg_right _ ht
      filter_upwards [(smooth_radialMap (p := (x, t)) hx).continuousAt
        (isOpen_ball.mem_nhds hm)] with p hp
      exact sub_eq_zero.mpr (((extend_agrees δ f).trans he) (ball_subset_closedBall hp))
    exact ((hD.iteratedFDeriv ℝ m).eq_of_nhds).trans (by simp)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let Φ (t : ℝ) (x : K) := A (x, t)
  have hc' : ContinuousOn (Function.uncurry Φ) (Ioo (-1) ε ×ˢ univ) := by
    intro p hp
    have hp' := hc (p := (p.2.val, p.1)) (hk' _ p.2.property) hp.1
    exact (hp'.comp (f := fun q : ℝ × K => (q.2.val, q.1))
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousAt).continuousWithinAt
  have ht := ContinuousOn.tendstoUniformly (f := Φ)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) hε) hc'
  rw [Metric.tendstoUniformlyOn_iff]
  intro u hu
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.tendstoUniformly_iff.mp ht u hu)] with t ht htu
  intro x hx
  have hn := hk' x hx
  have hD : (fun p : X × ℝ => reflected δ f (direction p.1) p.2 - g (radialMap p))
      =ᶠ[𝓝 (x, t)] D := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds (show 0 < t from ht)),
      continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hn)] with p hp hp'
    exact congrArg (· - g (radialMap p)) (extend_radial δ f (norm_direction hp') hp).symm
  rw [(hD.iteratedFDeriv ℝ m).eq_of_nhds, ← hz x hn]
  exact htu ⟨x, hx⟩

end Curvature.Extension.Ball
