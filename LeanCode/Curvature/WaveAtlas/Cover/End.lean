import Curvature.WaveAtlas.Cover.Original

/-!
# Restricting the end and extending translated core charts

For `st:fd203-3:cover` the new end uses the old coordinate
functions on the smaller source. A center at radial distance
at least 5r/2 from the inner edge has a compactly contained
closed 2r ball and a smooth translation on the entire old end.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open Green (endCap endTail)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N N₁ : ℕ}

namespace Layout

variable (L : Layout Y r R N)

def restrictedEnd (h : R ≤ H) : OpenPartialHomeomorph Y X where
  source := L.endPatch H
  target := exterior H
  toFun := L.Φ
  invFun := L.Φ.symm
  map_source' _ hx := hx.2
  map_target' x hx := by
    have hh : x ∈ L.Φ.target := L.end_target.symm.le (h.trans_lt hx)
    exact ⟨L.Φ.map_target hh,by rw [mem_preimage,L.Φ.right_inv hh]; exact hx⟩
  left_inv' _ hx := L.Φ.left_inv hx.1
  right_inv' _ hx := L.Φ.right_inv (L.end_target.symm.le (h.trans_lt hx))
  open_source := L.endPatch_open H
  open_target := (exterior H).isOpen
  continuousOn_toFun := L.Φ.continuousOn.mono inter_subset_left
  continuousOn_invFun := L.Φ.continuousOn_symm.mono fun _ hx =>
    L.end_target.symm.le (h.trans_lt hx)

theorem shifted_closed {p : Center r R} (hp : R+5*r/2 ≤ ‖p.val‖) :
    closedBall p.val (2*r) ⊆ L.Φ.target := by
  intro x hx
  rw [L.end_target]
  change R < ‖x‖
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hx
  linarith [norm_sub_norm_le p.val x,L.r_mem.1]

variable [IsManifold S ∞ Y]

theorem restricted_atlas (h : R ≤ H) : L.restrictedEnd h ∈ maximalAtlas S ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas L.end_atlas).mono inter_subset_left,
    (contMDiffOn_symm_of_mem_maximalAtlas L.end_atlas).mono fun _ hx =>
      L.end_target.symm.le (h.trans_lt hx)⟩

theorem extended_translation (p : X) :
    L.Φ.transHomeomorph (Homeomorph.subRight p) ∈ maximalAtlas S ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  have hs : ContMDiff S S ∞ (fun x : X => x+p) := contMDiff_iff_contDiff.mpr (by fun_prop)
  exact ⟨(contMDiffOn_of_mem_maximalAtlas L.end_atlas).sub_const p,
    (contMDiffOn_symm_of_mem_maximalAtlas L.end_atlas).comp hs.contMDiffOn fun _ hx => hx⟩

variable [T2Space Y]

omit [IsManifold S ∞ Y] in
theorem closure_translated (p : Center r R) (hp : R+5*r/2 ≤ ‖p.val‖) :
    closure (L.translated p).source ⊆ L.Φ.source ∩ L.Φ ⁻¹' closedBall p.val (2*r) :=
  closure_minimal (fun _ hx => ⟨hx.1,ball_subset_closedBall hx.2⟩)
    (compact_ball (L.shifted_closed hp)).isClosed

def translation_extension (p : Center r R) (hp : R+5*r/2 ≤ ‖p.val‖) :
    ChartExtension (L.translated p) where
  compact := (compact_ball (L.shifted_closed hp)).of_isClosed_subset isClosed_closure
    (L.closure_translated p hp)
  chart := L.Φ.transHomeomorph (Homeomorph.subRight p)
  atlas := L.extended_translation _
  contains := fun _ hx => (L.closure_translated p hp hx).1
  agrees := fun _ _ => rfl

end Layout

/-- Conditions used in the initial comparison lemma. No upper
radius bound is imposed on the additional charts. -/
structure Enlargement (L : Layout Y r R N) (E : Layout Y r H N₁) : Prop where
  large : R+5 ≤ H
  source : E.Φ.source = L.endPatch H
  same : EqOn E.Φ L.Φ E.Φ.source
  core : ∀ i, ∃ j, (E.φ j).EqOnSource (L.φ i)
  member : ∀ j, (∃ i, (E.φ j).EqOnSource (L.φ i)) ∨
    ∃ p : Center r R, R+5*r/2 ≤ ‖p.val‖ ∧ (E.φ j).EqOnSource (L.translated p)

end Curvature.WaveAtlas
