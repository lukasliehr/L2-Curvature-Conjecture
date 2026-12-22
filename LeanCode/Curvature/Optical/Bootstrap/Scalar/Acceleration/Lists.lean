import Curvature.Optical.Bootstrap.WeakRay.Geometry.Lists
import Curvature.Optical.Bootstrap.Resolvent.Comparison.Words
import Curvature.Optical.Potential.Distribution

/-!
# Real frame lists for the acceleration potential

For step 3 of `st:fd112-2:scalar`, use the same sum kP + χ/2
in the primitive, the matrix product and the defect term. The first
index of a full two-tensor is the differentiating direction.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace Word)
open Sobolev (Gradient)
open Heat (Profiles)
open Resolvent (gradientWords)

local notation "V" => ListSpace 1
local notation "Y" => ListSpace 2
local notation "G" => Gradient 2 V

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

def rotation : X →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun w => Potential.component (w 0) (w 1) x
    map_add' x y := PiLp.ext fun w => map_add (Potential.component (w 0) (w 1)) x y
    map_smul' c x := PiLp.ext fun w => map_smul (Potential.component (w 0) (w 1)) c x }

theorem rotation_apply (u : X) (i j : Fin 2) : rotation u ![i,j] = Potential.component i j u := rfl

def pack : Y →L[ℝ] G := (gradientWords 1).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem pack_apply (u : Y) (i j : Fin 2) : pack u i ![j] = u ![i,j] := by
  change u (Fin.cons i ![j]) = _
  exact congrArg u (by funext k; fin_cases k <;> rfl)

theorem pack_norm (u : Y) : ‖pack u‖ = ‖u‖ := (gradientWords 1).symm.norm_map u

private def product (a b : Y) : G :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun w => ∑ j, a ![i,j] * b ![j,w 0]

def multiply : Y →L[ℝ] Y →L[ℝ] G :=
  let B : Y →ₗ[ℝ] Y →ₗ[ℝ] G := LinearMap.mk₂ ℝ product
    (fun a b c => by
      refine PiLp.ext fun i => PiLp.ext fun w => ?_
      simp only [product,PiLp.toLp_apply,PiLp.add_apply,add_mul,Finset.sum_add_distrib])
    (fun c a b => by
      refine PiLp.ext fun i => PiLp.ext fun w => ?_
      simp only [product,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (fun a b c => by
      refine PiLp.ext fun i => PiLp.ext fun w => ?_
      simp only [product,PiLp.toLp_apply,PiLp.add_apply,mul_add,Finset.sum_add_distrib])
    (fun c a b => by
      refine PiLp.ext fun i => PiLp.ext fun w => ?_
      simp only [product,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
        mul_left_comm _ c])
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Y →ₗ[ℝ] G) ≃ₗ[ℝ] (Y →L[ℝ] G)).toLinearMap.comp B)

theorem multiply_apply (a b : Y) (i j : Fin 2) :
    multiply a b i ![j] = ∑ k, a ![i,k] * b ![k,j] := rfl

def dilate : ListSpace 0 →L[ℝ] Y →L[ℝ] G :=
  (ContinuousLinearMap.toSpanSingleton ℝ pack).comp (EuclideanSpace.proj (Fin.elim0 : Word 0))

theorem dilate_apply (a : ListSpace 0) (b : Y) (i j : Fin 2) :
    dilate a b i ![j] = a Fin.elim0 * b ![i,j] := congrArg (a Fin.elim0 * ·) (pack_apply b i j)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

def base : PlaneEvent → Y :=
  A.setting.list A.setting.kP + (1/2:ℝ) • A.setting.list A.setting.χ

def primitive (w : PlaneEvent → X) : PlaneEvent → G :=
  pack ∘ (base A - (1/2:ℝ) • (rotation ∘ w))

def quadratic : PlaneEvent → G :=
  let f := A.setting.list A.setting.kappaBar
  (fun z => WeakRay.tensor 1 (f z) (f z)) +
    (fun z => multiply (A.setting.list A.setting.χ z) (base A z)) -
    (fun z => dilate (A.setting.list (scalarField A.setting.defect) z) (base A z))

def error (e : PlaneEvent → X) : PlaneEvent → G :=
  WeakRay.dnTensor A (A.setting.list A.setting.kappaBar) -
    (1/2:ℝ) • (pack ∘ rotation ∘ e) + A.setting.n • quadratic A

end Curvature.Optical.Bootstrap.Scalar
