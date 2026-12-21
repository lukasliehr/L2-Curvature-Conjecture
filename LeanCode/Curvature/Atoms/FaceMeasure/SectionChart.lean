import Curvature.Atoms.FaceMeasure.Smooth
import Curvature.Bel.Boundary.Slicing
import Curvature.Measure.ChartDensity.Slice

/-!
# Smooth charts on the full sections of a null face

Lemma 105.1 (`st:fb156-1:face-measure`). A chart uses two smooth
coordinate functions on the face and an inverse parametrizing the
entire local level. This works for an interior time coordinate and
for the two tangential coordinates of a boundary chart.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

open Bel.Boundary
local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

abbrev Section (f : M → ℝ) (s : ℝ) := {p // f p = s}

structure SectionChart (f : M → ℝ) (s : ℝ) where
  U : Set M
  Y : Set Plane
  x : M → Plane
  param : Plane → M
  openU : IsOpen U
  openY : IsOpen Y
  coord : ContMDiffOn A S ∞ x U
  smooth : ContMDiffOn S A ∞ param Y
  level : ∀ y ∈ Y, f (param y) = s
  maps : MapsTo param Y U
  target : ∀ p ∈ U, f p = s → x p ∈ Y
  left : ∀ p ∈ U, f p = s → param (x p) = p
  right : ∀ y ∈ Y, x (param y) = y

variable {f : M → ℝ} {s : ℝ}

namespace SectionChart

variable (C : SectionChart f s) (p : Section f s)

open scoped Classical in
def inverse (y : Plane) : Section f s :=
  if hy : y ∈ C.Y then ⟨C.param y, C.level y hy⟩ else p

theorem inverse_apply {y : Plane} (hy : y ∈ C.Y) : (C.inverse p y).val = C.param y := by
  simp [inverse, hy]

def chart : OpenPartialHomeomorph (Section f s) Plane where
  source := Subtype.val ⁻¹' C.U
  target := C.Y
  toFun := C.x ∘ Subtype.val
  invFun := C.inverse p
  map_source' q hq := C.target q.val hq q.property
  map_target' y hy := by
    change (C.inverse p y).val ∈ C.U
    rw [C.inverse_apply p hy]
    exact C.maps hy
  left_inv' q hq := Subtype.ext ((C.inverse_apply p (C.target _ hq q.property)).trans
    (C.left _ hq q.property))
  right_inv' y hy := (congrArg C.x (C.inverse_apply p hy)).trans (C.right y hy)
  open_source := C.openU.preimage continuous_subtype_val
  open_target := C.openY
  continuousOn_toFun := C.coord.continuousOn.comp continuous_subtype_val.continuousOn
    (mapsTo_preimage _ _)
  continuousOn_invFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    (C.smooth.continuousOn.congr fun _ hy => C.inverse_apply p hy)

theorem transition (D : SectionChart f s) (q : Section f s) :
    ContDiffOn ℝ ∞ ((D.chart q) ∘ (C.chart p).symm)
      ((C.chart p).target ∩ (C.chart p).symm ⁻¹' (D.chart q).source) := by
  apply contMDiffOn_iff_contDiffOn.mp
  apply (D.coord.comp (C.smooth.mono (fun _ hx => hx.1)) ?_).congr
  · intro y hy
    exact congrArg D.x (C.inverse_apply p hy.1)
  · intro y hy
    rw [mem_preimage, ← C.inverse_apply p hy.1]
    exact hy.2

/-- An interior product chart induces the corresponding level chart. -/
def ofAdapted {p : M} (D : Adapted A p f) (hs : s ∈ Ioo D.a D.b) : SectionChart f s where
  U := D.e.source
  Y := D.Y
  x q := (D.e q).2
  param := D.param s
  openU := D.e.open_source
  openY := D.openY
  coord := (ContinuousLinearMap.snd ℝ ℝ Plane).contDiff.contMDiff.comp_contMDiffOn D.smooth
  smooth := D.param_smooth hs
  level := fun _ hy => D.level hs hy
  maps := fun _ hy => D.e.map_target (D.mem_target hs hy)
  target := fun _ hq _ => ((Bel.LevelCoordinate.Chart.target D).le (D.e.map_source hq)).2
  left := fun q hq he => by
    rw [Bel.LevelCoordinate.Chart.param, ← he, ← D.first _ hq, Prod.mk.eta, D.e.left_inv hq]
  right := fun _ hy => congrArg Prod.snd (D.e.right_inv (D.mem_target hs hy))

end SectionChart

def HasSectionCharts (f : M → ℝ) (s : ℝ) : Prop :=
  ∀ p : Section f s, ∃ C : SectionChart f s, p.val ∈ C.U

namespace HasSectionCharts
variable (h : HasSectionCharts f s)

@[implicit_reducible] def charted : ChartedSpace Plane (Section f s) where
  atlas := {e | ∃ (C : SectionChart f s) (p : Section f s), e = C.chart p}
  chartAt p := (h p).choose.chart p
  mem_chart_source p := (h p).choose_spec
  chart_mem_atlas p := ⟨_, p, rfl⟩

theorem manifold : letI := h.charted; IsManifold S ∞ (Section f s) := by
  letI := h.charted
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨C, p, rfl⟩ ⟨D, q, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id, inter_univ, Function.comp_id, Function.id_comp,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  exact C.transition p D q

theorem smooth : letI := h.charted
    ContMDiff S A ∞ (Subtype.val : Section f s → M) := by
  letI := h.charted
  letI := h.manifold
  intro p
  let C := (h p).choose
  have hp : p.val ∈ C.U := (h p).choose_spec
  have hc : ContMDiffAt S S ∞ (C.chart p) p :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source _ p)
  have he := C.target _ hp p.property
  apply ((C.smooth.contMDiffAt (C.openY.mem_nhds he)).comp p hc).congr_of_eventuallyEq
  filter_upwards [(C.chart p).open_source.eventually_mem (show p ∈ (C.chart p).source from hp)]
    with q hq using (C.left q.val hq q.property).symm

theorem immersion (p : Section f s) : letI := h.charted
    Function.Injective (mfderiv S A (Subtype.val : Section f s → M) p) := by
  letI := h.charted
  letI := h.manifold
  let C := (h p).choose
  have hp : p.val ∈ C.U := (h p).choose_spec
  have hc := (C.coord.contMDiffAt (C.openU.mem_nhds hp)).mdifferentiableAt (by simp)
  have he := mfderiv_comp p hc (h.smooth.mdifferentiable (by simp) p)
  intro u v huv
  apply (Atlas.differential (chart_mem_maximalAtlas (I := S) (n := ∞) p)
    (mem_chart_source Plane p)).injective
  change mfderiv S S (C.x ∘ (Subtype.val : Section f s → M)) p u =
    mfderiv S S (C.x ∘ (Subtype.val : Section f s → M)) p v
  rw [he]
  exact congrArg (mfderiv A S C.x p.val) huv

theorem chart_mem (C : SectionChart f s) (p : Section f s) : letI := h.charted
    C.chart p ∈ maximalAtlas S ∞ (Section f s) := by
  letI := h.charted
  letI := h.manifold
  exact subset_maximalAtlas (show C.chart p ∈ atlas Plane (Section f s) from ⟨C,p,rfl⟩)

end HasSectionCharts
end Curvature.Atoms
