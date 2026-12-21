import Curvature.Einstein.Reduced.Source
import Curvature.Geometry.Bochner.Derivative

/-!
# The coordinate metric and the matrix norm convention

For `st:einstein-a:reduced-def`, the matrix region uses operator norm,
while the earlier Ricci formulas use the Frobenius norm. Passing through
the finite array of entries identifies the differentiability assertions
without changing any directional derivative.
-/

open Filter Matrix Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein

open Sobolev (axis)

section Entries
open scoped Matrix.Norms.Frobenius

abbrev SmoothEntries (g : X → Sym 4) (U : Set X) :=
  ContDiffOn ℝ ∞ (fun x => (g x).val) U

private theorem from_entries {g : X → Sym 4} {U : Set X}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).val i j) U) : SmoothEntries g U := by
  let L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Mat 4 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact L.contDiff.comp_contDiffOn (f := fun x i j => (g x).val i j)
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (h i))

private theorem of_smooth_entries {g : X → Sym 4} {U : Set X} (ho : IsOpen U)
    (hg : SmoothEntries g U) (hd : MapsTo g U regular) :
    RicciCoordinates.Metric₂ (fun y => (g y).val) U :=
  ⟨ho,hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
    fun _ _ => symm _,fun _ hy => det_ne_zero (hd hy)⟩

end Entries

open scoped Matrix.Norms.L2Operator
open RicciCoordinates (G Q Jet)

def metric (g : X → Sym 4) : X → Chart.Form X :=
  RicciCoordinates.field (fun y => (g y).val)

theorem gram_metric (g : X → Sym 4) (x : X) :
    Chart.gram (metric g x) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = (g x).val :=
  RicciCoordinates.gram_form _

theorem metric_axis (g : X → Sym 4) (x : X) (i j : Fin 4) :
    metric g x (axis i) (axis j) = (g x).val i j := RicciCoordinates.form_axis _ i j

variable {g : X → Sym 4} {U : Set X} {x : X}

theorem raw_smooth (hg : ContDiffOn ℝ ∞ g U) : SmoothEntries g U :=
  from_entries (symmetric_entry hg)

theorem metric_smooth (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (metric g) U :=
  RicciCoordinates.field_regular (raw_smooth hg)

theorem metric₂ (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular) :
    RicciCoordinates.Metric₂ (fun y => (g y).val) U :=
  of_smooth_entries ho (raw_smooth hg) hd

theorem isMetricOn (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular) :
    Chart.IsMetricOn (metric g) U :=
  RicciCoordinates.chart_metric (metric₂ ho hg hd) (raw_smooth hg)

theorem jetArray_eq (hg : DifferentiableAt ℝ g x) :
    RicciCoordinates.grad (fun y => (g y).val) x = jetArray (jet g x) := by
  funext i
  have hh := ((selfAdjoint.submodule ℝ (Mat 4)).subtypeL.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hh (axis i)

theorem inverse_jet (hg : DifferentiableAt ℝ g x) (hd : g x ∈ regular) (i : Fin 4) :
    fderiv ℝ (fun y => (g y).val⁻¹) x (axis i) =
      RicciCoordinates.D (g x).val⁻¹ (jetArray (jet g x)) i := by
  have h₁ := (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.hasFDerivAt.comp x hg.hasFDerivAt
  have h₂ := matrix_inverse_differential (det_ne_zero hd)
  have he := ((h₂.1.differentiableAt (by simp)).hasFDerivAt.comp x h₁).fderiv
  refine (DFunLike.congr_fun he (axis i)).trans ?_
  rw [ContinuousLinearMap.comp_apply,h₂.2,neg_mul,neg_mul]
  rfl

theorem jet_smooth (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => jet g y i) U :=
  (hg.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem christoffel_eq (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)
    (hx : x ∈ U) (k i j : Fin 4) :
    christoffel (g x) (jet g x) k i j =
      Chart.christoffel (metric g) x (axis i) (axis j) k := by
  have h := RicciCoordinates.Γ_chart (metric₂ ho hg hd) (raw_smooth hg) hx k i j
  rw [RicciCoordinates.Γ,jetArray_eq ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp))] at h
  exact h

end Curvature.Einstein
