import Curvature.Exterior.PhysicalRays.Basic
import Curvature.Geometry.ChartChange

/-!
# Differentiating the eikonal equation on a fixed slice

For `st:fd094-2:physical-rays`, the identity for the time derivative
need only hold at one time on an open spatial neighbourhood. Symmetry
of the second differential is applied to an ambient representative.
-/

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.PhysicalRays

open Angular (Sphere Space)
open Optical.NormalData (Event column column_apply)

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem symbol_derivative (ht : t ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0)
    (u v : Space) :
    fderiv ℝ (fun z : Space × Space => d.H t z.1 z.2) (Y,P) (u,v) =
      ⟪d.W t Y P,u⟫ - ⟪d.V t Y P,v⟫ := by
  have hd := ((ScaledPhase.germ_spatial ht (d.H_germ ht Y hP)).differentiableAt
    (by simp)).hasFDerivAt
  have hu := hd.comp Y (hasFDerivAt_prodMk_left (𝕜 := ℝ) Y P)
  have hv := hd.comp P (hasFDerivAt_prodMk_right (𝕜 := ℝ) Y P)
  rw [ScaledPhase.W,ScaledPhase.V,inner_neg_left,sub_neg_eq_add,inner_gradient_left,
    inner_gradient_left]
  change _ = fderiv ℝ ((fun z : Space × Space => d.H t z.1 z.2) ∘
    (fun y => (y,P))) Y u + fderiv ℝ ((fun z : Space × Space => d.H t z.1 z.2) ∘
      (fun p => (Y,p))) P v
  rw [hu.fderiv,hv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← map_add]
  simp

/-- Spatial column of a spacetime differential, with the time slot omitted. -/
def spatialColumn : (Event →L[ℝ] ℝ) →L[ℝ] Space :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ Space Event ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space)

theorem spatialColumn_inner (A : Event →L[ℝ] ℝ) (v : Space) :
    ⟪spatialColumn A,v⟫ = A (0,v) :=
  column_apply (A.comp (ContinuousLinearMap.inr ℝ ℝ Space)) v

/-- The spatial chain rule for the eikonal equation cancels the
momentum derivative of the Hamiltonian against transport by V. -/
theorem differentiate (ht : t ∈ d.J) (Y : Space) {F : Event → ℝ}
    (hF : ContDiffAt ℝ ∞ F (t,Y))
    (hP : spatialColumn (fderiv ℝ F (t,Y)) ≠ 0)
    (he : (fun y => fderiv ℝ F (t,y) (1,0)) =ᶠ[𝓝 Y]
      (fun y => d.H t y (spatialColumn (fderiv ℝ F (t,y))))) :
    let P := spatialColumn (fderiv ℝ F (t,Y))
    ∃ L : Event →L[ℝ] Space, HasFDerivAt (spatialColumn ∘ fderiv ℝ F) L (t,Y) ∧
      L (1,d.V t Y P) = d.W t Y P := by
  intro P
  let A := fderiv ℝ (fderiv ℝ F) (t,Y)
  let L := spatialColumn.comp A
  have hA : HasFDerivAt (fderiv ℝ F) A (t,Y) :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (spatialColumn ∘ fderiv ℝ F) L (t,Y) :=
    spatialColumn.hasFDerivAt.comp (t,Y) hA
  refine ⟨L,hL,?_⟩
  have hY := hasFDerivAt_prodMk_right (𝕜 := ℝ) t Y
  have h₁ := (Chart.hasFDerivAt_eval hA (1,0)).comp Y hY
  have h₂ := ((ScaledPhase.germ_spatial ht (d.H_germ ht Y hP)).differentiableAt
    (by simp)).hasFDerivAt.comp Y ((hasFDerivAt_id (𝕜 := ℝ) Y).prodMk (hL.comp Y hY))
  have hd := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hsym := (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp)
  apply ext_inner_right ℝ
  intro u
  have hh : A (0,u) (1,0) =
      fderiv ℝ (fun z : Space × Space => d.H t z.1 z.2) (Y,P) (u,L (0,u)) :=
    DFunLike.congr_fun hd u
  rw [symbol_derivative d ht Y (P := P) hP] at hh
  change ⟪spatialColumn (A (1,d.V t Y P)),u⟫ = _
  rw [spatialColumn_inner,show A (1,d.V t Y P) (0,u) = A (0,u) (1,d.V t Y P)
    from hsym.eq _ _,show (1,d.V t Y P) = ((1:ℝ),(0:Space)) + (0,d.V t Y P)
      from by simp,map_add,hh,← spatialColumn_inner,real_inner_comm (d.V t Y P)]
  exact sub_add_cancel _ _

end Curvature.Exterior.PhysicalRays
