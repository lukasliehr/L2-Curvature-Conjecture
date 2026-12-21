import Curvature.WaveAtlas.Cover.Enlarge

/-!
# Fixed enlargement and label covers

Lemma `st:fd203-3:cover`. Choose all centers, the inner radius
and the finite subset before any datum is supplied. Every original
core center lies in the removed cap. This rules out equality of
an original core with a translate of the restricted end.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Green (endCap)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N : ℕ} {L : Layout Y r R N}

namespace Band

variable [IsManifold S ∞ Y] (B : Band L H)

theorem no_original (i : Fin N) (p : Center r H) :
    ¬ (L.φ i).EqOnSource (B.layout.translated p) := by
  intro he
  have ht : (0:X) ∈ (L.φ i).target := by
    rw [L.core_target]
    exact mem_ball_self (by linarith [L.r_mem.1])
  let x := (L.φ i).symm 0
  have hs : x ∈ (L.φ i).source := (L.φ i).map_target ht
  have hk : x ∈ endCap L.Φ H := B.margin i ⟨hs,by
    rw [mem_preimage,show L.φ i x = 0 from (L.φ i).right_inv ht]
    exact mem_closedBall_self (by linarith [L.r_mem.1])⟩
  have hx : x ∈ (B.layout.translated p).source := he.source_eq ▸ hs
  exact hk hx.1

theorem upper (j : Fin B.list.card) :
    (∃ i, B.layout.φ j = L.φ i) ∨ ∃ p : Center r R, B.layout.φ j = L.translated p ∧
      (L.Fresh p ∧ R+5*r/2 ≤ ‖p.val‖ ∧ ‖p.val‖ ≤ H+3*r) := by
  change (∃ i, L.chart (B.index j) = L.φ i) ∨
    ∃ p : Center r R, L.chart (B.index j) = L.translated p ∧ _
  cases e : B.index j with
  | inl i => exact .inl ⟨i,rfl⟩
  | inr p => exact .inr ⟨p,rfl,B.new p (e ▸ B.mem j)⟩

theorem outside (j : Fin B.list.card) :
    Disjoint (B.layout.smallClosed j) (L.endPatch (H+6)) := by
  apply Set.disjoint_left.mpr
  intro x hx ht
  unfold Layout.smallClosed at hx
  rcases B.upper j with ⟨i,hi⟩|⟨p,hp,_,_,hp'⟩
  · rw [hi] at hx
    exact B.margin i hx ⟨ht.1,show H < ‖L.Φ x‖ by linarith [show H+6 < ‖L.Φ x‖ from ht.2]⟩
  · rw [hp] at hx
    have hh : ‖L.Φ x - p.val‖ ≤ 5*r/4 := mem_closedBall_zero_iff.mp hx.2
    linarith [norm_sub_norm_le (L.Φ x) p.val,L.r_mem.2,show H+6 < ‖L.Φ x‖ from ht.2]

end Band

namespace Layout
variable [IsManifold S ∞ Y] [T2Space Y] [NoncompactSpace Y] (L : Layout Y r R N)

omit [IsManifold S ∞ Y] in
theorem band : ∃ H, Nonempty (Band L H) := by
  obtain ⟨H,hH,hm⟩ := L.radius_exists
  obtain ⟨T,ht,hb,hc⟩ := L.finite_band (H+3*r)
  exact ⟨H,⟨⟨hH,hm,T,ht,hb,hc⟩⟩⟩

theorem fixed_cover :
    (⋃ i, L.U i) = univ ∧ (∀ i, IsClosed (L.P i)) ∧
    (∀ i, IsCompact (L.P (some i))) ∧
    ∃ (H : ℝ) (B : Band L H), R+5 ≤ H ∧ Enlargement L B.layout ∧
      B.layout.K = endCap L.Φ H ∧
      (∀ j, Disjoint (B.layout.smallClosed j) (L.endPatch (H+6))) ∧
      (∀ i p, ¬ (L.φ i).EqOnSource (B.layout.translated p)) ∧
      Nonempty (Choice B.layout (H+6)) := by
  obtain ⟨H,⟨B⟩⟩ := L.band
  exact ⟨L.original_cover,L.P_closed,L.P_core_compact,H,B,B.large,B.enlarged,rfl,
    B.outside,B.no_original,B.layout.choose_charts _⟩

end Layout
end Curvature.WaveAtlas
