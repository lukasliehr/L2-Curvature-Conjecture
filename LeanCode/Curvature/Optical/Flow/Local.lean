import Curvature.Optical.Flow.Existence

/-!
# Uniqueness on an arbitrary time interval

Lemma 29.10(b,c), `st:optical-a:local-ode` (part06.tex, lines 3372–3402).
Near an equality time the maximum discrepancy on the segment to any
nearby time is bounded by a strict contraction of itself. The equality
set is therefore relatively open, even at included endpoints.
-/

open Filter Metric Set Curvature.Parabolic
open scoped NNReal Topology

namespace Curvature.Optical.Solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set (ℝ × E)} {V : ℝ × E → E} {k : ℕ∞} {q t : ℝ} {I : Set ℝ} {z z' : ℝ → E}

private theorem unique_segment (h : Solution U V I z) (h' : Solution U V I z')
    (hq : q ∈ I) (ht : t ∈ I) (he : z q = z' q) {K : ℝ≥0}
    (hsmall : ∀ s ∈ uIcc q t, (K : ℝ) * ‖s - q‖ < 1)
    (hvel : ∀ s ∈ uIcc q t, ‖V (s, z s) - V (s, z' s)‖ ≤ K * ‖z s - z' s‖) :
    z t = z' t := by
  have hs := h.interval.uIcc_subset hq ht
  obtain ⟨v, hv, hmax⟩ := isCompact_uIcc.exists_isMaxOn
    (nonempty_uIcc (a := q) (b := t)) ((h.cont.sub h'.cont).norm.mono hs)
  let B := ‖z v - z' v‖
  have hb (s : ℝ) (hs' : s ∈ uIcc q t) :
      ‖V (s, z s) - V (s, z' s)‖ ≤ K * B :=
    (hvel s hs').trans (mul_le_mul_of_nonneg_left (hmax hs') K.property)
  have hc := (convex_uIcc q t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := z - z') (f' := fun s => V (s, z s) - V (s, z' s))
    (fun s hs' => ((h.hasDerivWithinAt s (hs hs')).sub
      (h'.hasDerivWithinAt s (hs hs'))).mono hs)
    hb left_mem_uIcc hv
  have hB : B ≤ 0 := by
    by_contra! hpos
    have hc' : B ≤ (K : ℝ) * B * ‖v - q‖ := by
      simpa only [Pi.sub_apply, he, sub_self, sub_zero, B] using hc
    rw [mul_right_comm] at hc'
    exact (not_lt.mpr hc') (mul_lt_of_lt_one_left hpos (hsmall v hv))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax right_mem_uIcc).trans hB))

variable [FiniteDimensional ℝ E]

theorem eventuallyEq (h : Solution U V I z) (h' : Solution U V I z')
    (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (hq : q ∈ I) (he : z q = z' q) : z =ᶠ[𝓝[I] q] z' := by
  obtain ⟨r, hr, hZ⟩ := exists_cylinder hU (h.graph q hq)
  obtain ⟨_, K, _, hK⟩ := cylinder_maxima hv hk hr hr hZ
  have hLip {t : ℝ} := cylinder_lipschitz hv hk hZ (t := t) (K := K) (fun p hp => hK.2 ⟨p, hp, rfl⟩)
  have hn : ∀ᶠ s in 𝓝[I] q, (K : ℝ) * ‖s - q‖ < 1 := by
    have hcont : Continuous (fun s : ℝ => (K : ℝ) * ‖s - q‖) := by fun_prop
    exact hcont.continuousWithinAt.eventually (gt_mem_nhds (by simp))
  have hz : ∀ᶠ s in 𝓝[I] q, z s ∈ closedBall (z q) r :=
    (h.cont q hq).eventually (closedBall_mem_nhds _ hr)
  have hz' : ∀ᶠ s in 𝓝[I] q, z' s ∈ closedBall (z q) r := by
    rw [he]
    exact (h'.cont q hq).eventually (closedBall_mem_nhds _ hr)
  have htime : ∀ᶠ s in 𝓝[I] q, s ∈ Icc (q - r) (q + r) :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr))
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhdsWithin_iff.mp (hn.and (htime.and (hz.and hz')))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hδ)]
    with t ht ht'
  have hseg := ((convex_ball q δ).ordConnected.inter h.interval).uIcc_subset
    ⟨mem_ball_self hδ, hq⟩ ⟨ht', ht⟩
  refine unique_segment h h' hq ht he (K := K) (fun _ hs => (hbound (hseg hs)).1) ?_
  intro s hs
  obtain ⟨hs₁, hs₂, hs₃⟩ := (hbound (hseg hs)).2
  simpa only [dist_eq_norm] using (hLip hs₁).dist_le_mul (z s) hs₂ (z' s) hs₃

theorem unique_near (h : Solution U V I z) (h' : Solution U V I z')
    (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (hq : q ∈ interior I) (he : z q = z' q) : z =ᶠ[𝓝 q] z' := by
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hq)]
  exact h.eventuallyEq h' hU hv hk (interior_subset hq) he

theorem unique (h : Solution U V I z) (h' : Solution U V I z')
    (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (ht : t ∈ I) (he : z t = z' t) : EqOn z z' I := by
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp h.interval.isPreconnected
  let A := {s : I | z s = z' s}
  have hc : IsClosed A := isClosed_eq h.cont.restrict h'.cont.restrict
  have ho : IsOpen A := by
    refine Metric.isOpen_iff.mpr fun s hs => ?_
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp
      (h.eventuallyEq h' hU hv hk s.property hs)
    exact ⟨r, hr, fun u hu => hr' ⟨hu, u.property⟩⟩
  have hall := (show IsClopen A from ⟨hc, ho⟩).eq_univ ⟨⟨t, ht⟩, he⟩
  intro s hs
  exact show (⟨s, hs⟩ : I) ∈ A from hall.symm ▸ mem_univ _

end Curvature.Optical.Solution
