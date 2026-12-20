import Curvature.Optical.Flow.Solution
import Curvature.Parabolic.Path.Spatial
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local existence with a quantitative time window

Lemma 29.10(a), `st:optical-a:local-ode` (part06.tex, lines 3296–3371).
We use the fixed point in mathlib's Picard space itself. This supplies both
the displacement bound and membership in the original closed cylinder.
-/

open Filter Metric Set ODE Curvature.Parabolic
open scoped NNReal Topology

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set (ℝ × E)} {V : ℝ × E → E} {k : ℕ∞} {s a τ : ℝ} {x₀ : E}

def cylinder (s τ : ℝ) (x₀ : E) (a : ℝ) :=
  Icc (s - τ) (s + τ) ×ˢ closedBall x₀ a

omit [NormedSpace ℝ E] in
theorem exists_cylinder (hU : IsOpen U) (hp : (s, x₀) ∈ U) :
    ∃ r > 0, cylinder s r x₀ r ⊆ U := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  exact ⟨r, hr, by simpa only [cylinder, ← closedBall_prod_same, Real.closedBall_eq_Icc] using h⟩

/-- Uniform spatial Lipschitz bound obtained on each time section. -/
theorem cylinder_lipschitz (hV : SpatialRegular k U V) (hk : 1 ≤ k)
    (hZ : cylinder s τ x₀ a ⊆ U) {K : ℝ≥0}
    (hK : ∀ z ∈ cylinder s τ x₀ a, ‖spatialDeriv V z‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc (s - τ) (s + τ)) :
    LipschitzOnWith K (fun x => V (t, x)) (closedBall x₀ a) := by
  apply (convex_closedBall x₀ a).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · exact fun x hx => (hV.hasFDerivAt hk (t, x) (hZ ⟨ht, hx⟩)).differentiableAt
  · exact fun x hx => hK (t, x) ⟨ht, hx⟩

def localRadius (τ a L : ℝ) : ℝ := min τ (a / (2 * max 1 L))

theorem localRadius_pos {L : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    0 < localRadius τ a L := by
  unfold localRadius
  positivity

theorem localRadius_bound {L : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    L * localRadius τ a L ≤ a - a / 2 := by
  have hp := localRadius_pos (L := L) hτ ha
  have h : localRadius τ a L * (2 * max 1 L) ≤ a :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 L) hp.le).trans (by linarith)

variable [FiniteDimensional ℝ E]

/-- Compact extrema in the operator norm and in the state norm. -/
theorem cylinder_maxima (hV : SpatialRegular k U V) (hk : 1 ≤ k) (hτ : 0 < τ) (ha : 0 < a)
    (hZ : cylinder s τ x₀ a ⊆ U) :
    ∃ L K : ℝ≥0, IsGreatest ((fun z => ‖V z‖) '' cylinder s τ x₀ a) (L : ℝ) ∧
      IsGreatest ((fun z => ‖spatialDeriv V z‖) '' cylinder s τ x₀ a) (K : ℝ) := by
  have hne : (cylinder s τ x₀ a).Nonempty :=
    ⟨(s, x₀), ⟨sub_le_self _ hτ.le, le_add_of_nonneg_right hτ.le⟩, mem_closedBall_self ha.le⟩
  have hc : IsCompact (cylinder s τ x₀ a) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨z, hz, hl⟩ := hc.exists_isMaxOn hne (hV.cont.norm.mono hZ)
  obtain ⟨w, hw, hd⟩ := hc.exists_isMaxOn hne ((hV.continuous_deriv hk).norm.mono hZ)
  refine ⟨‖V z‖₊, ‖spatialDeriv V w‖₊, ⟨⟨z, hz, rfl⟩, ?_⟩, ⟨⟨w, hw, rfl⟩, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hl hp
  · rintro _ ⟨p, hp, rfl⟩
    exact hd hp

/-- Existence for each point of the smaller ball, with the exact radius
and the sharp displacement estimate from Lemma 29.10(a). -/
theorem local_ode (hV : SpatialRegular k U V) (hk : 1 ≤ k) (hτ : 0 < τ) (ha : 0 < a)
    (hZ : cylinder s τ x₀ a ⊆ U) {L K : ℝ≥0}
    (hL : ∀ z ∈ cylinder s τ x₀ a, ‖V z‖ ≤ L)
    (hK : ∀ z ∈ cylinder s τ x₀ a, ‖spatialDeriv V z‖ ≤ K)
    {b : E} (hb : b ∈ closedBall x₀ (a / 2)) :
    let δ := localRadius τ a L
    ∃ z, Solution U V (Icc (s - δ) (s + δ)) z ∧ z s = b ∧
      ∀ t ∈ Icc (s - δ) (s + δ), ‖z t - b‖ ≤ L * |t - s| ∧ z t ∈ closedBall x₀ a := by
  let δ := localRadius τ a L
  let J := Icc (s - δ) (s + δ)
  have hδ := (localRadius_pos (L := L) hτ ha).le
  have hs : s ∈ J := ⟨sub_le_self _ hδ, le_add_of_nonneg_right hδ⟩
  have hsub : J ⊆ Icc (s - τ) (s + τ) :=
    Icc_subset_Icc (sub_le_sub_left (min_le_left _ _) _) (add_le_add_right (min_le_left _ _) _)
  let t₀ : J := ⟨s, hs⟩
  have hpl : IsPicardLindelof (fun t x => V (t, x)) t₀ x₀ ⟨a, ha.le⟩
      ⟨a / 2, by positivity⟩ L K := by
    refine ⟨fun _ ht => cylinder_lipschitz hV hk hZ hK (hsub ht), ?_,
      fun t ht x hx => hL (t, x) ⟨hsub ht, hx⟩, ?_⟩
    · intro x hx
      exact hV.cont.comp (f := fun t => (t, x)) (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => hZ ⟨hsub ht, hx⟩
    · change (L : ℝ) * max (s + δ - s) (s - (s - δ)) ≤ a - a / 2
      rw [add_sub_cancel_left, sub_sub_cancel, max_self]
      exact localRadius_bound hτ ha
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hpl hb
  have h₀ : α.compProj s = b := by
    change α.compProj t₀ = b
    rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  have hmem (t : ℝ) : α.compProj t ∈ closedBall x₀ a :=
    α.compProj_mem_closedBall hpl.mul_max_le
  refine ⟨α.compProj, ⟨⟨s, hs⟩, ordConnected_Icc, α.continuous_compProj.continuousOn,
    fun t ht => hZ ⟨hsub ht, hmem t⟩, ?_⟩, h₀, ?_⟩
  · intro _ t ht
    apply hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun t _ => hmem t) b ht |>.congr_of_mem _ ht
    intro u hu
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem hu, FunSpace.next_apply]
  · intro t ht
    refine ⟨?_, hmem t⟩
    rw [← h₀, FunSpace.compProj_of_mem ht, FunSpace.compProj_of_mem hs, ← dist_eq_norm]
    exact α.lipschitzWith.dist_le_mul ⟨t, ht⟩ t₀

theorem exists_local_solution (hU : IsOpen U) (hV : SpatialRegular k U V) (hk : 1 ≤ k)
    (hp : (s, x₀) ∈ U) :
    ∃ δ > 0, ∃ z, Solution U V (Icc (s - δ) (s + δ)) z ∧ z s = x₀ := by
  obtain ⟨r, hr, hZ⟩ := exists_cylinder hU hp
  obtain ⟨L, K, hL, hK⟩ := cylinder_maxima hV hk hr hr hZ
  obtain ⟨z, hz, he, _⟩ := local_ode hV hk hr hr hZ
    (L := L) (K := K) (fun p h => hL.2 ⟨p, h, rfl⟩) (fun p h => hK.2 ⟨p, h, rfl⟩)
    (mem_closedBall_self (by positivity))
  exact ⟨_, localRadius_pos hr hr, z, hz, he⟩

end Curvature.Optical
