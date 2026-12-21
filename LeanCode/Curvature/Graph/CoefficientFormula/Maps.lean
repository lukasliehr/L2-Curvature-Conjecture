import Curvature.Graph.CoefficientFormula.Generic
import Curvature.Graph.FirstJets.Basic
import Curvature.Graph.SpatialFlow.Norms

/-!
# Linear terms in the graph coefficient formula

For `st:fd030-3:coefficients`, lower the Christoffel contribution
against the normal by the Koszul identity. This exhibits linearity
in the wave derivative without another inverse coefficient. All
three inputs are independent of one another in this formula.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram)

abbrev RSpace := SpatialFlow.Hessian
abbrev MSpace := SpatialFlow.DG
abbrev Raw := Hess × RSpace × MSpace

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

abbrev up := Einstein.CanonicalData.sliceIn

theorem up_apply (v : X) : up v = point 0 v := rfl

def form : Sym 4 →L[ℝ] Chart.Form Einstein.X :=
  LinearMap.toContinuousLinearMap {
    toFun M := RicciCoordinates.form M.val
    map_add' := by
      intro A B
      ext v w
      simp only [add_apply,Submodule.coe_add,RicciCoordinates.form_apply,Matrix.add_apply,
        add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r A
      ext v w
      simp only [smul_apply,Submodule.coe_smul_of_tower,RicciCoordinates.form_apply,
        Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_assoc] }

theorem form_apply (M : Sym 4) : form M = RicciCoordinates.form M.val := rfl

def label (c : Jet) (i : Fin 3) := up (c.2.1 (axis i))

def mixed (c : Jet) (m : MSpace) (v : Einstein.X) :=
  up (fderiv ℝ U c.1 (m v))

def connection (c : Jet) (m : MSpace) (i j : Fin 3) :=
  Chart.koszul (form.comp m) (E c i) (E c j) (N c)

def component (c : Jet) (i j : Fin 3) (z : Raw) : ℝ :=
  let p := c.2.2
  let v := z.1 (axis i) (axis j) • V c.1 +
    up (c.2.1 (z.2.1 (axis i) (axis j))) +
    p (axis j) • mixed c z.2.2 (label c i) +
    p (axis i) • mixed c z.2.2 (label c j) +
    (p (axis i) * p (axis j)) • mixed c z.2.2 (V c.1)
  form c.1 (N c) v + connection c z.2.2 i j

theorem component_add (c : Jet) (i j : Fin 3) (z w : Raw) :
    component c i j (z+w) = component c i j z + component c i j w := by
  simp only [component,mixed,connection,Chart.koszul_apply,ContinuousLinearMap.comp_apply,
    Prod.fst_add,Prod.snd_add,add_apply,add_smul,map_add,map_smul,smul_eq_mul]
  ring

theorem component_smul (c : Jet) (i j : Fin 3) (r : ℝ) (z : Raw) :
    component c i j (r • z) = r * component c i j z := by
  simp only [component,mixed,connection,Chart.koszul_apply,ContinuousLinearMap.comp_apply,
    Prod.smul_fst,Prod.smul_snd,smul_apply,map_add,map_smul,smul_eq_mul]
  ring

scoped instance rModule : Module ℝ RSpace := (inferInstance : NormedSpace ℝ RSpace).toModule
scoped instance mModule : Module ℝ MSpace := (inferInstance : NormedSpace ℝ MSpace).toModule
scoped instance pairModule : Module ℝ (RSpace × MSpace) :=
  (inferInstance : NormedSpace ℝ (RSpace × MSpace)).toModule
scoped instance rawModule : Module ℝ Raw := (inferInstance : NormedSpace ℝ Raw).toModule

scoped instance finiteRaw : FiniteDimensional ℝ Raw := by
  letI : FiniteDimensional ℝ (RSpace × MSpace) := Module.Finite.prod (R := ℝ) (M := RSpace) (N := MSpace)
  exact Module.Finite.prod (M := Hess) (N := RSpace × MSpace)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 8192 in
def untraced (c : Jet) : Raw →L[ℝ] FormArray := by
  exact LinearMap.toContinuousLinearMap {
    toFun z := WithLp.toLp 2 fun a => component c a.1 a.2 z
    map_add' := by
      intro z w
      apply PiLp.ext
      intro a
      exact component_add c a.1 a.2 z w
    map_smul' := by
      intro r z
      apply PiLp.ext
      intro a
      exact component_smul c a.1 a.2 r z }

theorem untraced_apply (c : Jet) (z : Raw) (i j : Fin 3) :
    untraced c z (i,j) = component c i j z := rfl

def traced (c : Jet) : Raw →L[ℝ] ℝ :=
  ∑ i, ∑ j, (gram c)⁻¹ i j •
    ((EuclideanSpace.proj (𝕜 := ℝ) (i,j)).comp (untraced c))

theorem traced_apply (c : Jet) (z : Raw) :
    traced c z = ∑ i, ∑ j, (gram c)⁻¹ i j * untraced c z (i,j) := by
  simp only [traced,sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  rfl

def A (c : Jet) : Hess →L[ℝ] ℝ :=
  (traced c).comp (ContinuousLinearMap.inl ℝ Hess (RSpace × MSpace))

def B (c : Jet) : RSpace →L[ℝ] ℝ :=
  (traced c).comp ((ContinuousLinearMap.inr ℝ Hess (RSpace × MSpace)).comp
    (ContinuousLinearMap.inl ℝ RSpace MSpace))

def C (c : Jet) : MSpace →L[ℝ] ℝ :=
  (traced c).comp ((ContinuousLinearMap.inr ℝ Hess (RSpace × MSpace)).comp
    (ContinuousLinearMap.inr ℝ RSpace MSpace))

theorem split (c : Jet) (h : Hess) (r : RSpace) (m : MSpace) :
    traced c (h,r,m) = A c h + (B c r + C c m) := by
  change _ = traced c (h,0,0) + (traced c (0,r,0) + traced c (0,0,m))
  rw [← map_add,← map_add]
  apply congrArg (traced c)
  ext <;> simp

end Curvature.Graph.CoefficientFormula
