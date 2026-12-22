import Curvature.Optical.Cut.Basic
import Curvature.Optical.ClosedData.Volume.Basis

/-!
# The oriented metric volume on local product charts

Use the positive time-first basis in `st:ff098-1:cut`. The alternating
form is intrinsic. Each chart component is a smooth metric density
times the determinant of its four columns.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

namespace CutAmbient

/-- Component of the time-first metric volume with the indicated columns. -/
def component (b : Basis Slot ℝ E) (g : E → Chart.Form E) (X : Slot → E → E) (z : E) :=
  Chart.basisDensity b (g z) * b.det (fun i => X i z)

theorem component_smooth {W : Set E} {g : E → Chart.Form E} (b : Basis Slot ℝ E)
    (hg : Chart.IsMetricOn g W) {X : Slot → E → E} (hX : ∀ i, ContDiffOn ℝ ∞ (X i) W) :
    ContDiffOn ℝ ∞ (component b g X) W := by
  refine (hg.basisDensity_smooth b).mul ?_
  simp only [Basis.det_apply,Matrix.det_apply',Basis.toMatrix_apply]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ?_)
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp_contDiffOn (hX i)

omit [FiniteDimensional ℝ E] in
theorem component_eq {b : Basis Slot ℝ E} {g : E → Chart.Form E} {z : E}
    {X : Slot → E → E} (F : V ≃ₗ[ℝ] Dual ℝ V) (L : V ≃ₗ[ℝ] E)
    {o : Orientation ℝ V Slot} (hb : (b.map L.symm).orientation = o)
    (hg : ∀ u v, F u v = g z (L u) (L v)) (u : Slot → V)
    (hu : ∀ i, X i z = L (u i)) :
    Bel.volume F o u = component b g X z := by
  have he : (Matrix.of fun i j => g z (b i) (b j)) = Chart.gram (g z) b := by
    ext i j
    rw [Matrix.of_apply,Chart.gram_apply]
  rw [ClosedData.volume_map F L b hb (fun v w => g z v w) hg,he,component,Chart.basisDensity]
  exact congrArg (_ * ·) (congrArg b.det (funext fun i => (hu i).symm))

end CutAmbient

namespace Negative

open CutAmbient OrientedVolume

variable {I : Opens ℝ} {a : Data (E := E) I M} {O W : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) {p : I × M}
    {χ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

def volume (p : I × M) := Bel.volume (a.smooth.flat p) (o.fibre p)

theorem volume_chart {t : I} (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ (box t χ).source)
    (ho : (coordinateBasis (box_atlas t hχ) hp (timeFirst o.basis)).orientation = o.fibre p)
    (X : Slot → TangentField (ℝ × E) (I × M)) :
    f.volume o p (fun i => X i p) =
      component (timeFirst o.basis) (coefficients (box t χ) a.metric)
        (fun i => vectorCoords (box t χ) (X i)) (box t χ p) := by
  let L := differential (box_atlas t hχ) hp
  refine component_eq _ L.toLinearEquiv ho ?_ _ (fun i => vectorCoords_apply _ hp (X i))
  intro u v
  rw [coefficients_apply (box_atlas t hχ) hp]
  exact (congrArg₂ (fun x y => a.metric p x y) (L.symm_apply_apply u) (L.symm_apply_apply v)).symm

theorem volume_smooth (hW : IsOpen W) (hw : W ⊆ O)
    {X : Slot → TangentField (ℝ × E) (I × M)} (hX : ∀ i, SmoothOn (X i) W) :
    ContMDiffOn A 𝓘(ℝ,ℝ) ∞ (fun q => f.volume o q (fun i => X i q)) W := by
  intro p hp
  obtain ⟨χ,hχ,hpos⟩ := o.local_positive p (hw hp)
  rw [nhdsWithin_eq_nhds.mpr (f.isOpen.mem_nhds (hw hp))] at hpos
  obtain ⟨hx,_⟩ := hpos.self_of_nhds
  let φ := box p.1 χ
  have hφ := box_atlas p.1 hχ
  have ho := φ.isOpen_inter_preimage_symm hW
  have hy : φ p ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨φ.map_source hx,by rwa [mem_preimage,φ.left_inv hx]⟩
  have he := component_smooth (timeFirst o.basis)
    ((a.smooth.chart_metric hφ).mono ho inter_subset_left)
    (fun i => vectorCoords_regularOn hφ (by simp) hW (hX i))
  apply ContMDiffAt.contMDiffWithinAt
  apply ((he.contDiffAt (ho.mem_nhds hy)).contMDiffAt.comp p
    (contMDiffAt_of_mem_maximalAtlas hφ hx)).congr_of_eventuallyEq
  filter_upwards [hpos] with q hq
  obtain ⟨hy',hh⟩ := hq
  exact f.volume_chart o hχ hy' hh X

theorem volume_frame (hp : p ∈ O) {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) :
    |f.volume o p ![a.T p,f.V p,(e 0).val,(e 1).val]| = 1 := by
  letI := tangent_finite A p
  let s := f.screen.fibre p
  have hs := f.screen.validAt hp
  let u := ![s.T,s.N,(e 0).val,(e 1).val]
  refine ClosedData.volume_abs (F := s.flat) (o.fibre p) u
    ((tangent_finrank (I := A) p).trans f.dimension_four) ?_
  have ht (i) := (s.mem.mp (e i).property).1
  have hn (i) := (s.mem.mp (e i).property).2
  have ht' (i) := (hs.symm _ _).trans (ht i)
  have hn' (i) := (hs.symm _ _).trans (hn i)
  intro i j
  fin_cases i <;> fin_cases j
  · exact hs.time
  · exact hs.orthogonal
  · exact ht 0
  · exact ht 1
  · exact hs.orthogonal'
  · exact hs.unit
  · exact hn 0
  · exact hn 1
  · exact ht' 0
  · exact hn' 0
  · exact he 0 0
  · exact he 0 1
  · exact ht' 1
  · exact hn' 1
  · exact he 1 0
  · exact he 1 1

end Negative
end Curvature.Optical
