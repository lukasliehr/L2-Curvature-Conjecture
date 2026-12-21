import Curvature.Introduction.End.Chart

/-!
# The label manifold and its fixed atlas

Definition `st:wave-atlas:atlas`. The geometry can be shared by
different data on the same labels. The original charts and the
translated end charts have their full prescribed domains. The
index type does not identify equal charts.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
local notation "S" => 𝓘(ℝ,X)

abbrev Center (r R : ℝ) := {p : X // R+2*r ≤ ‖p‖}
abbrev Index (r R : ℝ) (N : ℕ) := Fin N ⊕ Center r R

structure Layout (Y : Type*) [TopologicalSpace Y] [ChartedSpace X Y] (r R : ℝ) (N : ℕ) where
  r_mem : r ∈ Ioc (0:ℝ) 1
  R_ge : 1 ≤ R
  K : Set Y
  compact : IsCompact K
  Φ : OpenPartialHomeomorph Y X
  end_atlas : Φ ∈ maximalAtlas S ∞ Y
  end_source : Φ.source = Kᶜ
  end_target : Φ.target = (exterior R : Set X)
  φ : Fin N → OpenPartialHomeomorph Y X
  core_atlas : ∀ i, φ i ∈ maximalAtlas S ∞ Y
  core_target : ∀ i, (φ i).target = ball (0:X) (2*r)
  cover : K ∪ (Φ.source ∩ Φ ⁻¹' {x : X | R < ‖x‖ ∧ ‖x‖ ≤ R+3*r}) ⊆
    ⋃ i, (φ i).source ∩ φ i ⁻¹' ball (0:X) r

namespace Layout

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ} (L : Layout Y r R N) (p : Center r R)

theorem shifted (x : X) (hx : x ∈ ball (0:X) (2*r)) :
    x + p.val ∈ L.Φ.target := by
  rw [L.end_target]
  change R < ‖x+p.val‖
  rw [mem_ball,dist_zero_right] at hx
  have hh := norm_sub_le (x+p.val) x
  rw [add_sub_cancel_left] at hh
  linarith [p.property]

theorem ball_subset : ball p.val (2*r) ⊆ L.Φ.target := by
  intro x hx
  rw [mem_ball,dist_eq_norm] at hx
  simpa only [sub_add_cancel] using L.shifted p (x-p.val) (mem_ball_zero_iff.mpr hx)

def translated (p : Center r R) : OpenPartialHomeomorph Y X where
  source := L.Φ.source ∩ L.Φ ⁻¹' ball p.val (2*r)
  target := ball 0 (2*r)
  toFun x := L.Φ x - p.val
  invFun x := L.Φ.symm (x + p.val)
  map_source' x hx := mem_ball_zero_iff.mpr (by
    rw [← dist_eq_norm]; exact mem_ball.mp hx.2)
  map_target' x hx := by
    refine ⟨L.Φ.map_target (L.shifted p x hx),?_⟩
    rw [mem_preimage,L.Φ.right_inv (L.shifted p x hx),mem_ball,dist_eq_norm,
      add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hx
  left_inv' x hx := by rw [sub_add_cancel,L.Φ.left_inv hx.1]
  right_inv' x hx := by rw [L.Φ.right_inv (L.shifted p x hx),add_sub_cancel_right]
  open_source := L.Φ.continuousOn.isOpen_inter_preimage L.Φ.open_source isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := (L.Φ.continuousOn.mono inter_subset_left).sub continuousOn_const
  continuousOn_invFun := L.Φ.continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn
    (fun x hx => L.shifted p x hx)

def chart : Index r R N → OpenPartialHomeomorph Y X := Sum.elim L.φ L.translated

def inner (i : Index r R N) : Set Y := (L.chart i).source ∩ L.chart i ⁻¹' ball (0:X) r

def endPatch (R' : ℝ) : Set Y := L.Φ.source ∩ L.Φ ⁻¹' (exterior R' : Set X)

theorem chart_target (i : Index r R N) : (L.chart i).target = ball (0:X) (2*r) := by
  cases i with
  | inl i => exact L.core_target i
  | inr p => rfl

theorem inner_open (i : Index r R N) : IsOpen (L.inner i) :=
  (L.chart i).continuousOn.isOpen_inter_preimage (L.chart i).open_source isOpen_ball

theorem endPatch_open (R' : ℝ) : IsOpen (L.endPatch R') :=
  L.Φ.continuousOn.isOpen_inter_preimage L.Φ.open_source (exterior R').isOpen

theorem inner_cover (x : Y) : ∃ i, x ∈ L.inner i := by
  by_cases hx : x ∈ L.K ∪ (L.Φ.source ∩ L.Φ ⁻¹' {x : X | R < ‖x‖ ∧ ‖x‖ ≤ R+3*r})
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (L.cover hx)
    exact ⟨.inl i,hi⟩
  have hs : x ∈ L.Φ.source := by rw [L.end_source]; exact fun h => hx (.inl h)
  have he : R < ‖L.Φ x‖ := by
    have hh := L.Φ.map_source hs
    rw [L.end_target] at hh
    exact hh
  have hh : R+3*r < ‖L.Φ x‖ := lt_of_not_ge fun h => hx (.inr ⟨hs,he,h⟩)
  let c : Center r R := ⟨L.Φ x,by linarith [L.r_mem.1]⟩
  refine ⟨.inr c,⟨hs,mem_ball_self (by linarith [L.r_mem.1])⟩,?_⟩
  change L.Φ x - L.Φ x ∈ ball (0:X) r
  rw [sub_self]
  exact mem_ball_self L.r_mem.1

variable [IsManifold S ∞ Y]

theorem translated_atlas : L.translated p ∈ maximalAtlas S ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · exact ((contMDiffOn_of_mem_maximalAtlas L.end_atlas).mono inter_subset_left).sub
      contMDiffOn_const
  · exact (contMDiffOn_symm_of_mem_maximalAtlas L.end_atlas).comp
      (contMDiff_id.add contMDiff_const).contMDiffOn (fun x hx => L.shifted p x hx)

theorem chart_atlas (i : Index r R N) : L.chart i ∈ maximalAtlas S ∞ Y := by
  cases i with
  | inl i => exact L.core_atlas i
  | inr p => exact L.translated_atlas p

end Layout
end Curvature.WaveAtlas
