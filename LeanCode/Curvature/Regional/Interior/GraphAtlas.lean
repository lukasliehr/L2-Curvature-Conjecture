import Curvature.ScalarRegion.CutData
import Curvature.Bel.Region

/-!
# The ambient chart of a comparison graph

For `st:fd188-2:interior`, give the embedded graph itself its smooth
structure using the spatial projection. The assigned normal is smooth
by its conormal formula, including where the lower height is attained.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.GraphAtlas

open Bel
open ScalarRegion (CutData column graphRow)
local notation "X" => ChartSpace

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,ChartPoint)

variable (C : CutData)

theorem graph_smooth : ContDiffOn ℝ ∞ C.graph C.B :=
  C.smoothh.prodMk contDiffOn_id

theorem col_smooth (v : X) : ContDiffOn ℝ ∞ (fun x => column (fderiv ℝ C.h x) v) C.B :=
  ((C.smoothh.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const).prodMk
    contDiffOn_const

theorem density_smooth : ContDiffOn ℝ ∞ C.graphDensity C.B := by
  have hG := C.smoothg.smoothOn.comp (graph_smooth C) C.graph_sub
  unfold CutData.graphDensity ScalarRegion.areaWeight
  apply ContDiffOn.sqrt
  · simp only [Matrix.det_apply',Matrix.of_apply]
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    exact (hG.clm_apply (col_smooth C _)).clm_apply (col_smooth C _)
  · exact fun _ hx => (Real.sqrt_pos.mp (C.graphDensity_pos hx)).ne'

theorem normal_smooth : ContDiffOn ℝ ∞ C.T₀ C.B := by
  have hv := C.smooth_inverse.smoothOn.comp (graph_smooth C) C.graph_sub
  have hd := C.smoothh.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
  have hr : ContDiffOn ℝ ∞ (fun x => graphRow (fderiv ℝ C.h x)) C.B :=
    contDiffOn_const.sub (hd.clm_comp contDiffOn_const)
  have hk := (C.smooth_density.smoothOn.comp (graph_smooth C) C.graph_sub).div
    (density_smooth C) (fun _ hx => (C.graphDensity_pos hx).ne')
  exact (hk.neg.smul (hv.clm_apply hr)).congr (fun _ hx => C.normal_formula hx)

def project (p : C.Γ) : X := p.val.2

theorem project_mem (p : C.Γ) : project C p ∈ C.B := by
  obtain ⟨x,hx,h⟩ := p.property
  rw [project,← h]
  exact hx

theorem graph_project (p : C.Γ) : C.graph (project C p) = p.val := by
  obtain ⟨x,hx,h⟩ := p.property
  change C.graph p.val.2 = p.val
  rw [← h]
  rfl

theorem zero_mem : (0:X) ∈ C.B := mem_ball_self (C.toCylinder.radius_pos.trans C.strict)

open scoped Classical in
def param (x : X) : C.Γ :=
  if hx : x ∈ C.B then ⟨C.graph x,mem_image_of_mem _ hx⟩
  else ⟨C.graph 0,mem_image_of_mem _ (zero_mem C)⟩

theorem param_val {x : X} (hx : x ∈ C.B) : (param C x).val = C.graph x := by
  simp [param,hx]

def chart : OpenPartialHomeomorph C.Γ X where
  toFun := project C
  invFun := param C
  source := univ
  target := C.B
  open_source := isOpen_univ
  open_target := isOpen_ball
  map_source' _ _ := project_mem C _
  map_target' _ _ := trivial
  left_inv' p _ := Subtype.ext ((param_val C (project_mem C p)).trans (graph_project C p))
  right_inv' _ hx := congrArg Prod.snd (param_val C hx)
  continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    (C.continuous_graph.congr (fun _ hx => param_val C hx))

local instance charts : ChartedSpace X C.Γ := (chart C).singletonChartedSpace rfl
local instance manifold : IsManifold S ∞ C.Γ := (chart C).isManifold_singleton rfl

theorem atlas : chart C ∈ maximalAtlas S ∞ C.Γ :=
  chart_mem_maximalAtlas (show C.Γ from param C 0)

theorem smooth_project : ContMDiff S S ∞ (project C) :=
  fun p => contMDiffAt_of_mem_maximalAtlas (atlas C) (show p ∈ (chart C).source from trivial)

theorem smooth : ContMDiff S D₄ ∞ (Subtype.val : C.Γ → ChartPoint) := by
  rw [show (Subtype.val : C.Γ → ChartPoint) = C.graph ∘ project C from
    funext fun p => (graph_project C p).symm]
  exact fun p => ((graph_smooth C).contDiffAt (isOpen_ball.mem_nhds
    (project_mem C p))).contMDiffAt.comp p (smooth_project C p)

theorem push (p : C.Γ) (v : TangentSpace S p) :
    mfderiv S D₄ (Subtype.val : C.Γ → ChartPoint) p v =
      column (fderiv ℝ C.h (project C p)) (mfderiv S S (project C) p v) := by
  have hh := ((graph_smooth C).contDiffAt (isOpen_ball.mem_nhds
    (project_mem C p))).differentiableAt (by simp)
  rw [show (Subtype.val : C.Γ → ChartPoint) = C.graph ∘ project C from
    funext fun q => (graph_project C q).symm,
    mfderiv_comp _ hh.mdifferentiableAt ((smooth_project C).mdifferentiable (by simp) _),
    mfderiv_eq_fderiv,C.graph_derivative (project_mem C p)]
  rfl

theorem immersion (p : C.Γ) :
    Function.Injective (mfderiv S D₄ (Subtype.val : C.Γ → ChartPoint) p) := by
  intro u v he
  rw [push,push] at he
  have h := (ScalarRegion.column_injective _ he)
  have hp : p ∈ (chart C).source := trivial
  exact (Atlas.differential (atlas C) hp).injective h

theorem orthogonal (p : C.Γ) (v : TangentSpace S p) :
    C.g p.val (C.T₀ (project C p)) (mfderiv S D₄ Subtype.val p v) = 0 := by
  rw [push]
  have h := C.graph_ortho _ (project_mem C p) (mfderiv S S (project C) p v)
  change C.g (C.graph (project C p)) _ _ = 0 at h
  rwa [graph_project C p] at h

end Curvature.Regional.GraphAtlas
