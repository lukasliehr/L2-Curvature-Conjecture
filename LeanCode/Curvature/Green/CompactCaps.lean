import Curvature.Green.CompactCaps.Bounded

/-!
# Compact caps and closed exterior tails

For `st:fd205-1:caps` the lower bound is only needed at infinity.
Apply the proper comparison on a restricted chart, then adjoin a
compact annulus. The chart image of the resulting closed tail is
unbounded.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {s₀ s₁ s b : ℝ}

variable [T2Space M] [ConnectedSpace M] (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (ht : χ.target = (exterior s₀ : Set X))
    (h₀ : 0 < s₀) (hs : s₀ < s)
    (hb : 1 ≤ b) (hu : ∀ y ∈ χ.target, ∀ v, Atlas.coefficients χ g y v v ≤ b * ‖v‖ ^ 2)
    (hr : s₀ ≤ s₁) (hl : ∀ y ∈ exterior s₁, ∀ v : X, b⁻¹ * ‖v‖^2 ≤ Atlas.coefficients χ g y v v)

include hg hχ ht hb hu hr hl

theorem closed_far_tail {t : ℝ} (h : s₁ < t) : IsClosed (closedTail χ t) := by
  let ψ := (χ.symm.restrOpen (exterior s₁) (exterior s₁).isOpen).symm
  have ha : ψ ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mono (fun _ hx => hx.1),
      (contMDiffOn_symm_of_mem_maximalAtlas hχ).mono (fun _ hx => hx.1)⟩
  have hsub : (exterior s₁ : Set X) ⊆ χ.target := by rw [ht]; exact fun _ hx => hr.trans_lt hx
  have ht' : ψ.target = (exterior s₁ : Set X) := inter_eq_right.mpr hsub
  have hc : Comparison g ψ ψ.source b := by
    refine ⟨Subset.rfl,hb,?_⟩
    rw [ψ.image_source_eq_target,ht']
    exact fun y hy v => ⟨hl y hy v,hu y (hsub hy) v⟩
  have he : closedTail ψ t = closedTail χ t := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,h.trans_le hx.2⟩,hx.2⟩⟩
  rw [← he]
  exact (proper_comparison hg ha ht' hc h).1

include hs in
theorem closed_tail_of_far_lower : IsClosed (closedTail χ s) := by
  let t := max s s₁ + 1
  let A := closedBall (0:X) t ∩ {y : X | s ≤ ‖y‖}
  have ht' : s₁ < t := (le_max_right s s₁).trans_lt (lt_add_one _)
  have hs' : s < t := (le_max_left s s₁).trans_lt (lt_add_one _)
  have hk : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have ha : A ⊆ χ.target := by rw [ht]; exact fun _ hy => hs.trans_le hy.2
  have he : closedTail χ s = closedTail χ t ∪ χ.symm '' A := by
    ext p
    constructor
    · intro hp
      rcases le_total t ‖χ p‖ with h|h
      · exact Or.inl ⟨hp.1,h⟩
      exact Or.inr ⟨χ p,⟨mem_closedBall_zero_iff.mpr h,hp.2⟩,χ.left_inv hp.1⟩
    · rintro (hp|⟨y,hy,rfl⟩)
      · exact ⟨hp.1,hs'.le.trans hp.2⟩
      exact ⟨χ.map_target (ha hy),by rw [χ.right_inv (ha hy)]; exact hy.2⟩
  rw [he]
  exact (closed_far_tail hg hχ ht hb hu hr hl ht').union
    (hk.image_of_continuousOn (χ.continuousOn_symm.mono ha)).isClosed

include h₀ hs

theorem compact_caps (hk : IsCompact χ.sourceᶜ) (hc : hg.LengthComplete) :
    (endCap χ s).Nonempty ∧ IsCompact (endCap χ s) ∧ IsClosed (closedTail χ s) ∧ ¬CompactSpace M := by
  have hh := closed_tail_of_far_lower hg hχ ht hs hb hu hr hl
  refine ⟨cap_nonempty ht h₀ hs,cap_compact hχ ht h₀ hs hg hb hu hk hc,hh,?_⟩
  intro h
  obtain ⟨D,hD⟩ := hh.isCompact.exists_bound_of_continuousOn
    (χ.continuousOn.mono (show closedTail χ s ⊆ χ.source from fun _ hp => hp.1))
  let x := EuclideanSpace.single (0:Fin 3) (max s D + 1)
  have hxs : s < max s D + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have hx : ‖x‖ = max s D + 1 := by simp [x,abs_of_pos ((h₀.trans hs).trans hxs)]
  have hy : x ∈ χ.target := by rw [ht]; exact (hs.trans hxs).trans_eq hx.symm
  have hh' := hD (χ.symm x) ⟨χ.map_target hy,by rw [χ.right_inv hy,hx]; exact hxs.le⟩
  rw [χ.right_inv hy,hx] at hh'
  exact ((le_max_right s D).trans_lt (lt_add_one _)).not_ge hh'

end Curvature.Green
