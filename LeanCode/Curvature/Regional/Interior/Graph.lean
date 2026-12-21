import Curvature.Regional.Interior.GraphAtlas
import Curvature.Registration.Family.Caps.Transfer

/-!
# Induced metric on the graph of normal-coordinate height

For `st:fd188-2:interior`, identify both columns of the induced
bilinear form in the spatial chart. This also fixes its measure
and avoids any freedom to choose a second graph normal.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.GraphAtlas

open Bel
open ScalarRegion (CutData column)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,ChartPoint)

variable (C : CutData)

attribute [local instance] charts manifold

abbrev metric := inducedField S D₄ (Subtype.val : C.Γ → ChartPoint) (Region.ambientForm C.g)

theorem metric_apply (p : C.Γ) (v w : TangentSpace S p) :
    metric C p v w = C.g p.val (mfderiv S D₄ Subtype.val p v) (mfderiv S D₄ Subtype.val p w) := rfl

theorem metric_positive (p : C.Γ) (v : TangentSpace S p) (hv : v ≠ 0) : 0 < metric C p v v := by
  have hh := C.ortho_positive (Y := mfderiv S D₄ (Subtype.val : C.Γ → ChartPoint) p v) (C.graph_sub (project_mem C p)) (C.graph_unit _ (project_mem C p))
  rw [graph_project C p] at hh
  exact hh (orthogonal C p v) ((map_ne_zero_iff _ (immersion C p)).mpr hv)

theorem coefficients {x : X} (hx : x ∈ C.B) (v w : X) :
    Atlas.coefficients (chart C) (metric C) x v w =
      C.g (C.graph x) (column (fderiv ℝ C.h x) v) (column (fderiv ℝ C.h x) w) := by
  obtain ⟨p,hp,rfl⟩ := (chart C).surjOn hx
  let L := Atlas.differential (atlas C) hp
  have he (u) : mfderiv S S (project C) p (L.symm u) = u := L.apply_symm_apply _
  rw [Atlas.coefficients_apply (atlas C) hp,metric_apply,push,push]
  change C.g p.val (column _ (mfderiv S S (project C) p (L.symm v)))
      (column _ (mfderiv S S (project C) p (L.symm w))) =
    C.g (C.graph (project C p)) _ _
  rw [he,he,graph_project]
  rfl

theorem metric_smooth : SmoothMetric S (metric C) := by
  refine ⟨?_,?_,?_⟩
  · intro p u v
    have hp := C.graph_sub (project_mem C p)
    rw [graph_project] at hp
    exact C.symm hp _ _
  · intro p u v he
    by_contra hn
    have hh := metric_positive C p _ (sub_ne_zero.mpr hn)
    rw [map_sub (metric C p),he,sub_self,zero_apply] at hh
    exact lt_irrefl _ hh
  intro p a _ i j
  let v := finBasis ℝ X i
  let w := finBasis ℝ X j
  have hG := C.smoothg.smoothOn.comp (graph_smooth C) C.graph_sub
  refine ⟨C.B,_,isOpen_ball,project_mem C p,
    (hG.clm_apply (col_smooth C v)).clm_apply (col_smooth C w),?_⟩
  intro y hy
  have he : chartMetric S (metric C) a y = Atlas.coefficients (chart C) (metric C) y :=
    chartMetric_eq_coefficients (metric C) a hy.2
  dsimp only
  rw [he,coefficients C hy.2]
  rfl

theorem riemannian : IsRiemannian S (metric C) := ⟨metric_smooth C,metric_positive C⟩

def graph : Region.Graph C.g C.T where
  points := C.Γ
  H := X
  I := S
  atlas := chartExtensions_of_smooth contMDiff_id
  smooth := smooth C
  extension := chartExtensions_of_smooth (smooth C)
  graph := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
    exact congrArg C.graph (show x = y from h)
  immersion := immersion C
  spacelike := riemannian C
  normal z := C.T₀ z.2
  normal_smooth := fun p => ((normal_smooth C).contDiffAt (isOpen_ball.mem_nhds
    (project_mem C p))).contMDiffAt.comp p (smooth_project C p)
  unit := by
    rintro _ ⟨x,hx,rfl⟩
    exact C.graph_unit x hx
  future := by
    rintro _ ⟨x,hx,rfl⟩
    exact C.graph_future x hx
  perpendicular := orthogonal C

end Curvature.Regional.GraphAtlas
