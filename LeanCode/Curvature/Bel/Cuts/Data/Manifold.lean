import Curvature.Bel.Cuts.Data.Level
import Curvature.Geometry.MetricAtlas

/-!
# The level hypersurface as a smooth manifold

For `st:fd021-1:cut-data`, use the entire family of adapted
ambient charts on a regular zero level. Each chart inverse is
the given level parametrization on its open parameter domain.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel.Cuts.Level

open Sobolev (Domain)
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Level n V}

local notation "S" => 𝓘(ℝ,Domain n)
local notation "A" => 𝓘(ℝ,V)

namespace Param

variable (C : L.Param) (p : L.Z)

open scoped Classical in
def lift (y : Domain n) : L.Z :=
  if hy : y ∈ C.Y then ⟨C.X y,C.X_level hy⟩ else p

theorem lift_apply {y : Domain n} (hy : y ∈ C.Y) : (C.lift p y).val = C.X y := by
  simp [lift,hy]

def chart : OpenPartialHomeomorph L.Z (Domain n) where
  source := Subtype.val ⁻¹' C.e.target
  target := C.Y
  toFun := C.free ∘ Subtype.val
  invFun := C.lift p
  map_source' _ hx := C.free_mem hx
  map_target' y hy := by
    change (C.lift p y).val ∈ C.e.target
    rw [C.lift_apply p hy]
    exact C.X_mem hy
  left_inv' x hx :=
    Subtype.ext ((C.lift_apply p (C.free_mem hx)).trans (C.left hx x.property.2))
  right_inv' y hy := (congrArg C.free (C.lift_apply p hy)).trans (C.right hy)
  open_source := C.e.open_target.preimage continuous_subtype_val
  open_target := C.openY
  continuousOn_toFun := C.free_smooth.continuousOn.comp continuous_subtype_val.continuousOn
    (mapsTo_preimage _ _)
  continuousOn_invFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    (C.X_smooth.continuousOn.congr fun _ hy => C.lift_apply p hy)

theorem transition (D : L.Param) (q : L.Z) :
    ContDiffOn ℝ ∞ ((D.chart q) ∘ (C.chart p).symm)
      ((C.chart p).target ∩ (C.chart p).symm ⁻¹' (D.chart q).source) := by
  apply (D.free_smooth.comp (C.X_smooth.mono (fun _ hx => hx.1)) ?_).congr
  · intro y hy
    exact congrArg D.free (C.lift_apply p hy.1)
  · intro y hy
    rw [← C.lift_apply p hy.1]
    exact hy.2

end Param

variable (L)

instance charted : ChartedSpace (Domain n) L.Z where
  atlas := {e | ∃ (C : L.Param) (p : L.Z), e = C.chart p}
  chartAt p := (L.param_at p.property).choose.chart p
  mem_chart_source p := (L.param_at p.property).choose_spec.1
  chart_mem_atlas p := ⟨_,p,rfl⟩

instance manifold : IsManifold S ∞ L.Z := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨C,p,rfl⟩ ⟨D,q,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,range_id,
    preimage_id,inter_univ,Function.comp_id,Function.id_comp,
    OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
  exact C.transition p D q

theorem chart_mem (C : L.Param) (p : L.Z) : C.chart p ∈ maximalAtlas S ∞ L.Z :=
  subset_maximalAtlas (show C.chart p ∈ atlas (Domain n) L.Z from ⟨C,p,rfl⟩)

theorem smooth_val : ContMDiff S A ∞ (Subtype.val : L.Z → V) := by
  intro p
  let C := (L.param_at p.property).choose
  have hp : p.val ∈ C.e.target := (L.param_at p.property).choose_spec.1
  have hc : ContMDiffAt S S ∞ (C.chart p) p := contMDiffAt_of_mem_maximalAtlas
    (L.chart_mem C p) hp
  have h := (C.X_smooth.contDiffAt (C.openY.mem_nhds (C.free_mem hp))).contMDiffAt
  apply (h.comp p hc).congr_of_eventuallyEq
  filter_upwards [(C.chart p).open_source.eventually_mem
    (show p ∈ (C.chart p).source from hp)] with q hq
  exact (C.left hq q.property.2).symm

theorem immersion (p : L.Z) :
    Function.Injective (mfderiv S A (Subtype.val : L.Z → V) p) := by
  let C := (L.param_at p.property).choose
  have hp : p.val ∈ C.e.target := (L.param_at p.property).choose_spec.1
  have hc := ((C.free_smooth.contDiffAt (C.e.open_target.mem_nhds hp)).differentiableAt
    (by simp)).mdifferentiableAt
  have he := mfderiv_comp p hc (L.smooth_val.mdifferentiable (by simp) p)
  intro u v huv
  apply (Atlas.differential (L.chart_mem C p) (show p ∈ (C.chart p).source from hp)).injective
  change mfderiv S S (C.free ∘ (Subtype.val : L.Z → V)) p u =
    mfderiv S S (C.free ∘ (Subtype.val : L.Z → V)) p v
  rw [he]
  exact congrArg (mfderiv A S C.free p.val) huv

end Curvature.Bel.Cuts.Level
