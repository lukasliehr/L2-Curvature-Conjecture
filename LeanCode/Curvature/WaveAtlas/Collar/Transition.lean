import Curvature.WaveAtlas.Collar.Domains

/-!
# The wave diffeomorphism in the initial labels

For `st:graph-a:setting` use the transition of two actual smooth
charts to identify the full source of Z. On the end this preserves
the entire original patch beyond R', including labels whose images
might be outside the prescribed metric estimates.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open NormalFoliation (Data)
open Einstein (point spacetime)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "Q₄" => 𝓘(ℝ,Einstein.X)


namespace Collar

open NormalFoliation (box box_source box_target box_atlas)

variable {p : CollarParameters} {D : MaximalData} (C : Collar p D) (i : C.W)

def fullDomain := (p.interval : Set ℝ) ×ˢ (C.full i : Set X)

def transition : OpenPartialHomeomorph (ℝ × X) (ℝ × X) :=
  (box p.origin (C.label i)).symm.trans (C.chart i).e

theorem box_symm (s : p.interval) {ξ : X} (hξ : ξ ∈ C.full i) :
    (box p.origin (C.label i)).symm (s.val,ξ) = (s,(C.label i).symm ξ) := by
  have hh : (s,(C.label i).symm ξ) ∈ (box p.origin (C.label i)).source := by
    rw [box_source]
    exact ⟨mem_univ _,(C.label i).map_target (C.full_target i hξ)⟩
  have he := (box p.origin (C.label i)).left_inv hh
  rwa [NormalFoliation.box_apply,(C.label i).right_inv (C.full_target i hξ)] at he

theorem transition_source : (C.transition i).source = C.fullDomain i := by
  rw [transition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
  ext z
  constructor
  · rintro ⟨hz,he⟩
    obtain ⟨q,hq,rfl⟩ := (box p.origin (C.label i)).surjOn hz
    rw [mem_preimage,(box p.origin (C.label i)).left_inv hq,(C.chart i).mem_source,
      C.patch_eq] at he
    exact ⟨q.1.property,he.2⟩
  · rintro ⟨hs,hξ⟩
    refine ⟨by rw [box_target]; exact ⟨hs,C.full_target i hξ⟩,?_⟩
    let s : p.interval := ⟨z.1,hs⟩
    rw [mem_preimage,C.box_symm i s hξ,(C.chart i).mem_source]
    exact C.from_label i hξ

theorem transition_target : (C.transition i).target = (C.chart i).e.target := by
  rw [transition,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
    box_source,inter_eq_left]
  intro z hz
  have he := ((C.chart i).mem_source _).mp ((C.chart i).e.map_target hz)
  exact ⟨mem_univ _,((C.patch_eq i).subset he).1⟩

theorem transition_apply (s : p.interval) {ξ : X} (hξ : ξ ∈ C.full i) :
    C.transition i (s.val,ξ) = (s.val,C.Y i (s.val,ξ)) := by
  rw [transition,OpenPartialHomeomorph.trans_apply,C.box_symm i s hξ,
    (C.chart i).chart_apply s (C.from_label i hξ),Y,(C.chart i).label_apply]

theorem transition_smooth : ContDiffOn ℝ ∞ (C.transition i) (C.fullDomain i) := by
  rw [← C.transition_source]
  exact Curvature.Atlas.smooth_change (box_atlas p.origin (C.label_atlas i)) (C.chart i).atlas

theorem transition_inverse_smooth :
    ContDiffOn ℝ ∞ (C.transition i).symm (C.chart i).e.target := by
  rw [← C.transition_target]
  exact Curvature.Atlas.smooth_change (C.chart i).atlas (box_atlas p.origin (C.label_atlas i))

theorem Y_smooth : ContDiffOn ℝ ∞ (C.Y i) (C.fullDomain i) := by
  refine (C.transition_smooth i).snd.congr (fun z hz => ?_)
  have he := congrArg Prod.snd (C.transition_apply i ⟨z.1,hz.1⟩ hz.2)
  exact he.symm

theorem Z_smooth : ContDiffOn ℝ ∞ (C.Z i) (C.fullDomain i) := by
  refine (spacetime.contDiff.comp_contDiffOn (C.transition_smooth i)).congr (fun z hz => ?_)
  exact congrArg spacetime (C.transition_apply i ⟨z.1,hz.1⟩ hz.2).symm

end Collar
end Curvature.WaveAtlas
