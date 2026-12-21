import Curvature.Optical.Endpoint
import Curvature.Optical.Flow.Smooth

/-!
# Dependence on initial data and continuation

Lemma 29.15 (`sc:optical:ODE-supplier`). In (c) it suffices to
have the stated family of solutions. The initial time can be either
endpoint. In (d) a single cylinder works on a closed half-radius ball.
Both continuations in (e) keep the original curve on its entire domain.
-/

open Filter Metric Set Curvature.Parabolic
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U Q : Set (ℝ × E)} {V : ℝ × E → E} {W : Set E} {a b s : ℝ}
    {k ℓ : ℕ∞} {z : ℝ × E → E}

/-- Part (c). Joint regularity needs no uniform bound on the solutions. -/
theorem cylinder_dependence (ho : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (hℓ : ContDiffOn ℝ ℓ V U) (hs : s ∈ Icc a b)
    (hz : ∀ x ∈ W, Solution U V (Icc a b) (fun t => z (t,x))) (he : ∀ x ∈ W, z (s,x) = x) :
    ContDiffOn ℝ (min k (ℓ + 1)) z (Ioo a b ×ˢ W) := by
  let G (p : ℝ × E) := (p.1,s,p.2)
  have hc : ContDiff ℝ (min k (ℓ + 1)) G :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hm : MapsTo G (Ioo a b ×ˢ W) (flowDomain U V) :=
    fun p hp => (hz p.2 hp.2).subset_flowTime hs (he _ hp.2) (Ioo_subset_Icc_self hp.1)
  exact ((contDiffOn_flow ho hv hk hℓ).comp hc.contDiffOn hm).congr fun p hp =>
    ((hz p.2 hp.2).flow_eq ho hv hk hs (he _ hp.2) (Ioo_subset_Icc_self hp.1)).symm

/-- Part (d), already valid under the hypotheses of (c) at order one. -/
theorem initial_cylinder (ho : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    {x : E} (hp : (s,x) ∈ U) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ cylinder s ε x r ⊆ U ∧
      ∀ y ∈ closedBall x (r / 2), ∃ w, Solution U V (Icc (s-ε) (s+ε)) w ∧
        w s = y ∧ MapsTo w (Icc (s-ε) (s+ε)) (closedBall x r) := by
  obtain ⟨r, hr, hZ⟩ := exists_cylinder ho hp
  obtain ⟨L, K, hL, hK⟩ := cylinder_maxima hv hk hr hr hZ
  let ε := localRadius r r L
  have he : ε ≤ r := min_le_left _ _
  refine ⟨ε,r,localRadius_pos hr hr,hr,?_,?_⟩
  · exact fun _ hp => hZ ⟨Icc_subset_Icc (sub_le_sub_left he s) (add_le_add_right he s) hp.1,hp.2⟩
  · intro y hy
    obtain ⟨w, hw, hwy, hm⟩ := local_ode hv hk hr hr hZ (L := L) (K := K)
      (fun p h => hL.2 ⟨p,h,rfl⟩) (fun p h => hK.2 ⟨p,h,rfl⟩) hy
    exact ⟨w,hw,hwy,fun t ht => (hm t ht).2⟩

/-- Parts (d) and (e) for a jointly smooth field. -/
theorem ode_supplier (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ V U) :
    (∀ s x, (s,x) ∈ U → ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ cylinder s ε x r ⊆ U ∧
      ∀ y ∈ ball x (r / 2), ∃ w, Solution U V (Icc (s-ε) (s+ε)) w ∧
        w s = y ∧ MapsTo w (Icc (s-ε) (s+ε)) (closedBall x r)) ∧
    ∀ Q : Set (ℝ × E), IsCompact Q → Q ⊆ U → ∀ a b : ℝ, a < b →
      (∀ w, Solution U V (Ico a b) w → (∀ t ∈ Ico a b, (t,w t) ∈ Q) →
        ∃ δ > 0, ∃ u, Solution U V (Icc a (b+δ)) u ∧ EqOn u w (Ico a b)) ∧
      (∀ w, Solution U V (Ioc a b) w → (∀ t ∈ Ioc a b, (t,w t) ∈ Q) →
        ∃ δ > 0, ∃ u, Solution U V (Icc (a-δ) b) u ∧ EqOn u w (Ioc a b)) := by
  have hr := spatialRegular_of_smooth ho hv
  constructor
  · intro s x hx
    obtain ⟨ε,r,hε,hr,hsub,h⟩ := initial_cylinder ho hr le_top hx
    exact ⟨ε,r,hε,hr,hsub,fun y hy => h y (ball_subset_closedBall hy)⟩
  · intro Q hQ hu a b hab
    exact ⟨fun _ => compact_right ho hr le_top hQ hu hab,
      fun _ => compact_left ho hr le_top hQ hu hab⟩

end Curvature.Optical
