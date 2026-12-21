import Curvature.Geometry.FoliatedMetric
import Curvature.WaveAtlas.Local.Basic
import Curvature.WaveAtlas.Cover.Original

/-!
# Product charts into the original wave patches

For Lemma 132.24 (`st:fd203-3:product`) use the product of the
open time interval and the given smooth manifold. Both directions
of the restricted chart are smooth in the original product atlas.
The target condition is on the inverse normal label.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Einstein (point spacetime spacePart)
open NormalFoliation (box box_source box_target box_atlas)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

def interval (a : ℝ) : Opens ℝ := ⟨Ioo (-(2*a)) (2*a),isOpen_Ioo⟩

abbrev OpenSlab (a : ℝ) (Y : Type*) := ↥(interval a) × Y

def center {a : ℝ} (ha : 0 < a) : interval a := ⟨0,by constructor <;> linarith⟩

def place {a : ℝ} {Y : Type*} (q : OpenSlab a Y) : ℝ × Y := (q.1.val,q.2)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

theorem mem_time (hT : 2*a < T) (s : interval a) : s.val ∈ Ioo (-T) T :=
  Ioo_subset_Ioo (neg_le_neg hT.le) hT.le s.property

namespace Layout
variable (L : Layout Y r R N)

def label (i : L.Patches) : OpenPartialHomeomorph Y X :=
  (L.θ i).trans (OpenPartialHomeomorph.ofSet (Domains.F r R i) (Domains.F r R i).isOpen)

theorem label_source (i : L.Patches) : (L.label i).source = L.U i := rfl

theorem label_target (i : L.Patches) : (L.label i).target = (Domains.F r R i : Set X) := by
  change (Domains.F r R i : Set X) ∩ (L.θ i).target = _
  exact inter_eq_left.mpr (subset_closure.trans (L.P_target i))

theorem label_mem [IsManifold S ∞ Y] (i : L.Patches) :
    L.label i ∈ maximalAtlas S ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas (L.θ_atlas i)).mono inter_subset_left,
    (contMDiffOn_symm_of_mem_maximalAtlas (L.θ_atlas i)).mono inter_subset_right⟩

end Layout

namespace PatchFamily

variable [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

def chart (a : ℝ) (ha : 0 < a) (α : A) (i : L.Patches) :
    OpenPartialHomeomorph (OpenSlab a Y) Einstein.X :=
  (box (center ha) (L.label i)).trans (Q.patch α i).chart

theorem chart_apply (ha : 0 < a) (α : A) (i : L.Patches) (p : OpenSlab a Y) :
    Q.chart a ha α i p = Q.local_map α i (place p) := rfl

theorem chart_time (ha : 0 < a) (α : A) (i : L.Patches) (p : OpenSlab a Y) :
    Q.chart a ha α i p 0 = p.1.val := rfl

theorem chart_source (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches) :
    (Q.chart a ha α i).source = {p | p.2 ∈ L.U i} := by
  rw [chart,OpenPartialHomeomorph.trans_source,box_source,L.label_source,(Q.patch α i).chart_source]
  exact Set.ext fun p => ⟨fun h => h.1.2,fun h => ⟨⟨trivial,h⟩,mem_time hT p.1,trivial⟩⟩

theorem chart_target (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches) :
    (Q.chart a ha α i).target =
      {z | z 0 ∈ Ioo (-(2*a)) (2*a) ∧
        (Q.patch α i).Xinv (z 0,spacePart z) ∈ Domains.F r R i} := by
  have he (z : Einstein.X) :
      (Q.patch α i).chart.symm z = (z 0,(Q.patch α i).Xinv (z 0,spacePart z)) := by
    rw [Patch.Xinv,Einstein.spacetime_apply,Einstein.point_spacePart]
    rfl
  rw [chart,OpenPartialHomeomorph.trans_target,box_target,L.label_target,(Q.patch α i).chart_target]
  ext z
  rw [mem_inter_iff,mem_preimage,he]
  exact ⟨fun h => h.2,fun h => ⟨mem_time hT (⟨z 0,h.1⟩ : interval a),h⟩⟩

theorem chart_smooth (ha : 0 < a) (α : A) (i : L.Patches) :
    ContMDiffOn A₄ D₄ ∞ (Q.chart a ha α i) (Q.chart a ha α i).source :=
  (contMDiffOn_iff_contDiffOn.mpr ((Q.patch α i).flow_setting.smooth_Z (Flow.c Λ*T))).comp
    ((contMDiffOn_of_mem_maximalAtlas (box_atlas (center ha) (L.label_mem i))).mono
      inter_subset_left) inter_subset_right

theorem chart_inverse_smooth (ha : 0 < a) (α : A) (i : L.Patches) :
    ContMDiffOn D₄ A₄ ∞ (Q.chart a ha α i).symm (Q.chart a ha α i).target :=
  (contMDiffOn_symm_of_mem_maximalAtlas (box_atlas (center ha) (L.label_mem i))).comp
    ((contMDiffOn_iff_contDiffOn.mpr ((Q.patch α i).flow_setting.smooth_inverse
      (Flow.c Λ*T))).mono inter_subset_left) inter_subset_right

theorem chart_stays (ha : 0 < a) (hT : 2*a < T) (hc : Flow.c Λ*T ≤ r/32)
    (α : A) (i : L.Patches) {p : OpenSlab a Y} (hp : p.2 ∈ L.U i) :
    Q.chart a ha α i p ∈ Einstein.NormalFlow.slab T (Domains.Ω r R i) :=
  Patch.stays i (Q.patch α i) L.r_mem.1 hc (mem_time hT p.1) (subset_closure hp.2)

end PatchFamily
end Curvature.WaveAtlas
