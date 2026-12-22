import Curvature.Optical.Bootstrap.Resolvent.Summands.Covector
import Curvature.Optical.Massive.Rows.First

/-!
# The real covector summand

For `st:fd112-2:resolvent` at j = 1, the covector enters the second
slot. The two scalar rows are divergence and the curl with derivative
direction first. The connection on the output pair is trivial.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Massive (W₁ ScalarPair Covector block₁)
open Columns
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 350000

def iota₁ : ListSpace 1 →L[ℝ] W₁ :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 (0,includeOne u)
    map_add' u v := (WithLp.equiv 2 _).injective
      (Prod.ext (zero_add _).symm (map_add includeOne u v))
    map_smul' c u := (WithLp.equiv 2 _).injective
      (Prod.ext (smul_zero c).symm (map_smul includeOne c u)) }

def jmath₁ : X →L[ℝ] W₁ :=
  LinearMap.toContinuousLinearMap {
    toFun z := WithLp.toLp 2 (includeReal z,0)
    map_add' u v := (WithLp.equiv 2 _).injective
      (Prod.ext (map_add includeReal u v) (zero_add _).symm)
    map_smul' c u := (WithLp.equiv 2 _).injective
      (Prod.ext (map_smul includeReal c u) (smul_zero c).symm) }

def project₁ : W₁ →L[ℝ] ListSpace 1 :=
  takeOne.comp ((WithLp.sndL 2 ℂ ScalarPair Covector).restrictScalars ℝ)

def contract₁ : Gradient 2 (ListSpace 1) →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 ![∑ i, g i ![i],g 0 ![1] - g 1 ![0]]
    map_add' g h := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [Finset.sum_add_distrib]
      abel
    map_smul' c g := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [mul_add,mul_sub] }

theorem iota₁_apply (u : ListSpace 1) : iota₁ u = WithLp.toLp 2 (0,includeOne u) := rfl
theorem jmath₁_apply (u : X) : jmath₁ u = WithLp.toLp 2 (includeReal u,0) := rfl

theorem contract₁_apply (g : Gradient 2 (ListSpace 1)) :
    contract₁ g = WithLp.toLp 2 ![∑ i, g i ![i],g 0 ![1] - g 1 ![0]] := rfl

theorem first_contraction (g : Gradient 2 (ListSpace 1)) :
    block₁.A (WithLp.toLp 2 fun i => iota₁ (g i)) = jmath₁ (contract₁ g) := by
  apply Massive.W₁_ext <;>
    simp [Massive.A₁_apply,Massive.divCurl_apply,Massive.divCurlStar_apply,
      iota₁_apply,jmath₁_apply,includeOne_apply,includeReal_apply,contract₁_apply]

def first : Summand 1 X block₁ where
  valid := ⊤
  iota := iota₁
  jmath := jmath₁
  project := project₁
  contract := contract₁
  outputRotation := 0
  iota_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [iota₁_apply,WithLp.norm_toLp_snd,norm_includeOne,one_mul]
  jmath_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    rw [jmath₁_apply,WithLp.norm_toLp_fst,norm_includeReal]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr one_le_two)
  project_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (takeOne_le w.ofLp.2).trans (WithLp.norm_snd_le _ w)
  project_valid _ := Submodule.mem_top
  project_iota u _ := take_include u
  parallel_iota u := by
    change WithLp.toLp 2 (0,Massive.turnCovector (includeOne u)) = _
    rw [include_turn,iota₁_apply]
  parallel_jmath z := by
    change WithLp.toLp 2 (0,Massive.turnCovector 0) = jmath₁ 0
    rw [map_zero,map_zero]
    rfl
  parallel_project w := take_turn w.ofLp.2
  contraction g _ := first_contraction g

theorem first_valid (u : ListSpace 1) : u ∈ first.valid := Submodule.mem_top

theorem first_zero (g : Gradient 2 (ListSpace 1)) :
    first.contract g 0 = ∑ i, g i ![i] := rfl

theorem first_one (g : Gradient 2 (ListSpace 1)) :
    first.contract g 1 = g 0 ![1] - g 1 ![0] := rfl

end Curvature.Optical.Bootstrap.Resolvent
