import Curvature.Graph.SpatialFlow.Basic

/-!
# The linear and quadratic parts of spatial differentiation

The differential of the spatial velocity is linear in the first
metric jet. Its second differential separates a linear contribution
of the second metric jet from a bilinear contribution of two first
jets. Each resulting coefficient is smooth on the same open domain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)
open Einstein.CanonicalData (sliceIn)
open Einstein (Sym)

scoped instance : NormedAddCommGroup (DG →L[ℝ] Hessian) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DG) (F := Hessian)
scoped instance : NormedSpace ℝ (DG →L[ℝ] Hessian) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := DG) (F := Hessian)

scoped instance : NormedAddCommGroup (DDG →L[ℝ] Hessian) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DDG) (F := Hessian)
scoped instance : NormedSpace ℝ (DDG →L[ℝ] Hessian) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := DDG) (F := Hessian)

scoped instance : NormedAddCommGroup (DG →L[ℝ] DG →L[ℝ] Hessian) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DG) (F := DG →L[ℝ] Hessian)
scoped instance : NormedSpace ℝ (DG →L[ℝ] DG →L[ℝ] Hessian) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := DG) (F := DG →L[ℝ] Hessian)

def K (c : Input) : X →L[ℝ] Einstein.X := sliceIn.comp c.2

def Plinear (c : Input) : DG →L[ℝ] EndX :=
  (ContinuousLinearMap.compL ℝ X (Sym 4) X (fderiv ℝ U c.1)).comp
    ((ContinuousLinearMap.compL ℝ X Einstein.X (Sym 4)).flip (K c))

def Rlinear (c : Input) : DDG →L[ℝ] Hessian :=
  LinearMap.toContinuousLinearMap {
    toFun := fun D => (ContinuousLinearMap.compL ℝ X (Sym 4) X
      (c.2.inverse.comp (fderiv ℝ U c.1))).comp (D.bilinearComp (K c) (K c))
    map_add' := by
      intro A B
      ext1 v
      ext1 w
      exact map_add (c.2.inverse.comp (fderiv ℝ U c.1))
        (A (K c v) (K c w)) (B (K c v) (K c w))
    map_smul' := by
      intro r A
      ext1 v
      ext1 w
      exact map_smul (c.2.inverse.comp (fderiv ℝ U c.1)) r (A (K c v) (K c w)) }

private def bilinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] E →ₗ[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

def Rquadratic (c : Input) : DG →L[ℝ] DG →L[ℝ] Hessian :=
  let B := fderiv ℝ (fderiv ℝ U) c.1
  let F (A D : DG) : Hessian := (ContinuousLinearMap.compL ℝ X X X c.2.inverse).comp
      (B.bilinearComp (A.comp (K c)) (D.comp (K c)))
  let L : DG →ₗ[ℝ] DG →ₗ[ℝ] Hessian :=
    LinearMap.mk₂ ℝ F
      (by intro A D H; ext1 v; ext1 w; simp [F])
      (by intro a A H; ext1 v; ext1 w; simp [F])
      (by intro A D H; ext1 v; ext1 w; simp [F])
      (by intro a A H; ext1 v; ext1 w; simp [F])
  bilinear (E := DG) (F := Hessian) L

theorem Plinear_apply (c : Input) (A : DG) (v : X) :
    Plinear c A v = fderiv ℝ U c.1 (A (point 0 (c.2 v))) := rfl

theorem Rlinear_apply (c : Input) (D : DDG) (v w : X) :
    Rlinear c D v w =
      c.2.inverse (fderiv ℝ U c.1 (D (point 0 (c.2 v)) (point 0 (c.2 w)))) := rfl

theorem Rquadratic_apply (c : Input) (A B : DG) (v w : X) :
    Rquadratic c A B v w =
      c.2.inverse (fderiv ℝ (fderiv ℝ U) c.1
        (A (point 0 (c.2 v))) (B (point 0 (c.2 w)))) := rfl

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun c : Input => c.2.inverse) domain := by
  refine domain_open.contDiffOn_iff.mpr fun c hc => ?_
  exact (show c.2.IsInvertible from hc.2).contDiffAt_map_inverse.comp c contDiffAt_snd

theorem K_smooth (v : X) : ContDiffOn ℝ ∞ (fun c : Input => K c v) domain :=
  sliceIn.contDiff.comp_contDiffOn (contDiffOn_snd.clm_apply contDiffOn_const)

theorem dU_smooth : ContDiffOn ℝ ∞ (fderiv ℝ U) Einstein.admissible :=
  FirstJets.U_smooth.fderiv_of_isOpen Einstein.isOpen_admissible (by simp)

theorem d₂U_smooth :
    ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ U)) Einstein.admissible :=
  dU_smooth.fderiv_of_isOpen Einstein.isOpen_admissible (by simp)

theorem Plinear_smooth : ContDiffOn ℝ ∞ Plinear domain := by
  refine contDiffOn_clm_apply.mpr fun A => contDiffOn_clm_apply.mpr fun v => ?_
  exact (dU_smooth.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply
    (A.contDiff.comp_contDiffOn (K_smooth v))

theorem Rlinear_smooth : ContDiffOn ℝ ∞ Rlinear domain := by
  refine contDiffOn_clm_apply.mpr fun D => contDiffOn_clm_apply.mpr fun v =>
    contDiffOn_clm_apply.mpr fun w => ?_
  exact inverse_smooth.clm_apply ((dU_smooth.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply
    ((D.contDiff.comp_contDiffOn (K_smooth v)).clm_apply (K_smooth w)))

theorem Rquadratic_smooth : ContDiffOn ℝ ∞ Rquadratic domain := by
  refine contDiffOn_clm_apply.mpr fun A => contDiffOn_clm_apply.mpr fun B =>
    contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  exact inverse_smooth.clm_apply (((d₂U_smooth.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply
    (A.contDiff.comp_contDiffOn (K_smooth v))).clm_apply
      (B.contDiff.comp_contDiffOn (K_smooth w)))

end Curvature.Graph.SpatialFlow
