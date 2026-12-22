import Curvature.Optical.Bootstrap.Resolvent.Summands.TraceFree

/-!
# The real trace-free tensor summand

For `st:fd112-2:resolvent` at j = 2, the trace-free input occupies
the first slot. Its divergence is in the second slot and acquires
the same square-root factor as the massive block.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Massive (W₂ stf Covector block₂)
open Massive.Commutator (tensorS)
open Columns
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 350000

def iota₂ : ListSpace 2 →L[ℝ] W₂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 (includeTwo u,0)
    map_add' u v := (WithLp.equiv 2 _).injective
      (Prod.ext (map_add includeTwo u v) (zero_add _).symm)
    map_smul' c u := (WithLp.equiv 2 _).injective
      (Prod.ext (map_smul includeTwo c u) (smul_zero c).symm) }

private def covectorSlot : ListSpace 1 →L[ℝ] W₂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 (0,includeOne u)
    map_add' u v := (WithLp.equiv 2 _).injective
      (Prod.ext (zero_add _).symm (map_add includeOne u v))
    map_smul' c u := (WithLp.equiv 2 _).injective
      (Prod.ext (smul_zero c).symm (map_smul includeOne c u)) }

def jmath₂ : ListSpace 1 →L[ℝ] W₂ := (√2 : ℝ) • covectorSlot

def project₂ : W₂ →L[ℝ] ListSpace 2 :=
  takeTwo.comp ((WithLp.fstL 2 ℂ (stf ℂ) Covector).restrictScalars ℝ)

def contract₂ : Gradient 2 (ListSpace 2) →L[ℝ] ListSpace 1 :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 fun w => ∑ i, g i ![i,w 0]
    map_add' g h := by
      apply PiLp.ext
      intro w
      simp only [PiLp.add_apply,Finset.sum_add_distrib]
    map_smul' c g := by
      apply PiLp.ext
      intro w
      simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum] }

theorem iota₂_apply (u : ListSpace 2) : iota₂ u = WithLp.toLp 2 (includeTwo u,0) := rfl
theorem jmath₂_apply (v : ListSpace 1) :
    jmath₂ v = (√2 : ℝ) • (WithLp.toLp 2 (0,includeOne v) : W₂) := rfl

theorem contract₂_apply (g : Gradient 2 (ListSpace 2)) (j : Fin 2) :
    contract₂ g ![j] = ∑ i, g i ![i,j] := rfl

theorem second_contraction (g : Gradient 2 (ListSpace 2)) (hg : ∀ i, g i ∈ stf ℝ) :
    block₂.A (WithLp.toLp 2 fun i => iota₂ (g i)) = jmath₂ (contract₂ g) := by
  let G : Gradient 2 W₂ := WithLp.toLp 2 fun i => iota₂ (g i)
  have he : Massive.covectorRows G = 0 := rfl
  have hh : Massive.div₂Star G = 0 := by
    apply Subtype.ext
    rw [Massive.div₂Star_val,he,map_zero,neg_zero]
    rfl
  have hd : Massive.div₂ G = includeOne (contract₂ g) := by
    apply PiLp.ext
    intro j
    rw [Massive.div₂_apply,includeOne_apply,contract₂_apply,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (includeTwo (g i)).val ![i,j] = _
    rw [includeTwo_val,Massive.stfProject_fixed ℝ (hg i),includeReal_apply]
  change Massive.contract₂ G = _
  rw [Massive.contract₂_apply,hh,hd,jmath₂_apply]

def second : Summand 2 (ListSpace 1) block₂ where
  valid := stf ℝ
  iota := iota₂
  jmath := jmath₂
  project := project₂
  contract := contract₂
  outputRotation := tensorS ℝ 1
  iota_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [iota₂_apply,WithLp.norm_toLp_fst,one_mul]
    exact includeTwo_le u
  jmath_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    rw [jmath₂_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      WithLp.norm_toLp_snd,norm_includeOne]
  project_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (takeTwo_le w.ofLp.1).trans (WithLp.norm_fst_le _ w)
  project_valid w := takeTwo_mem w.ofLp.1
  project_iota _ hu := take_include_two hu
  parallel_iota u := by
    change WithLp.toLp 2 (Massive.turnTensor (includeTwo u),Massive.turnCovector 0) = _
    rw [include_turn_two,map_zero,iota₂_apply]
  parallel_jmath z := by
    rw [jmath₂_apply,jmath₂_apply,ContinuousLinearMap.map_smul_of_tower]
    change (√2 : ℝ) • (WithLp.toLp 2 (Massive.turnTensor 0,Massive.turnCovector (includeOne z)) : W₂) = _
    rw [map_zero,include_turn]
  parallel_project w := take_turn_two w.ofLp.1
  contraction := second_contraction

theorem second_valid (u : ListSpace 2) : u ∈ second.valid ↔ u ∈ stf ℝ := Iff.rfl

theorem second_contract (g : Gradient 2 (ListSpace 2)) (j : Fin 2) :
    second.contract g ![j] = ∑ i, g i ![i,j] := rfl

end Curvature.Optical.Bootstrap.Resolvent
