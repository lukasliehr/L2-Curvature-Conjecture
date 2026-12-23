import Curvature.Geometry.Causal.Basic

/-!
# The two pieces of a causal curve at a time

A finite subdivision of `[a,b]` into causal pieces has a first and a last piece, and at every time
`s` strictly between `a` and `b` one piece that ends at `s` and one that starts at `s`, with a
common positive length and inside `[a,b]`.
-/

open Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Showcase.Curves

open Curvature.Causal (Piece Pieces)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {N : ∀ p : M, TangentSpace I p} {c : ℝ → M} {a b s : ℝ}

theorem first_piece (h : Pieces I g N c a b) :
    ∃ ε > 0, a + ε ≤ b ∧ Piece I g N c a (a + ε) := by
  induction h with
  | @single a b h =>
    exact ⟨b - a, sub_pos.mpr h.lt, by linarith, by rwa [add_sub_cancel]⟩
  | append _ h₂ i₁ _ =>
    obtain ⟨ε, hε, hb, hp⟩ := i₁
    exact ⟨ε, hε, hb.trans h₂.lt.le, hp⟩

theorem last_piece (h : Pieces I g N c a b) :
    ∃ ε > 0, a ≤ b - ε ∧ Piece I g N c (b - ε) b := by
  induction h with
  | @single a b h =>
    exact ⟨b - a, sub_pos.mpr h.lt, by linarith, by rwa [sub_sub_cancel]⟩
  | append h₁ _ _ i₂ =>
    obtain ⟨ε, hε, ha, hp⟩ := i₂
    exact ⟨ε, hε, h₁.lt.le.trans ha, hp⟩

/-- At a time strictly inside a finite subdivision there is a causal piece on each side. -/
theorem piece_sides (h : Pieces I g N c a b) (hs : s ∈ Ioo a b) :
    ∃ ε > 0, a ≤ s - ε ∧ s + ε ≤ b ∧ Piece I g N c (s - ε) s ∧ Piece I g N c s (s + ε) := by
  induction h with
  | @single a b h =>
    have h₁ := min_le_left (s - a) (b - s)
    have h₂ := min_le_right (s - a) (b - s)
    have hε : 0 < min (s - a) (b - s) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    exact ⟨_, hε, by linarith, by linarith, h.mono (by linarith) hs.2.le (by linarith),
      h.mono hs.1.le (by linarith) (by linarith)⟩
  | @append a b d h₁ h₂ i₁ i₂ =>
    rcases lt_trichotomy s b with hb | rfl | hb
    · obtain ⟨ε, hε, ha, hd, hp⟩ := i₁ ⟨hs.1, hb⟩
      exact ⟨ε, hε, ha, hd.trans h₂.lt.le, hp⟩
    · obtain ⟨ε, hε, ha, hp⟩ := last_piece h₁
      obtain ⟨δ, hδ, hd, hq⟩ := first_piece h₂
      have hl := min_le_left ε δ
      have hr := min_le_right ε δ
      have hm : 0 < min ε δ := lt_min hε hδ
      exact ⟨_, hm, by linarith, by linarith, hp.mono (by linarith) le_rfl (by linarith),
        hq.mono le_rfl (by linarith) (by linarith)⟩
    · obtain ⟨ε, hε, ha, hd, hp⟩ := i₂ ⟨hb, hs.2⟩
      exact ⟨ε, hε, h₁.lt.le.trans ha, hd, hp⟩

end Curvature.Showcase.Curves
