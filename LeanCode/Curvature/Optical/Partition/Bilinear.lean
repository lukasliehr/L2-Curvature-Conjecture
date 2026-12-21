import Curvature.Optical.Partition.Labels

/-!
# Bilinear Leibniz rule with labelled factors

Each subset in the smaller powerset contributes one subset
containing the new label and one subset omitting it. This keeps
all multiplicities, even for coincident directions.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Partition

variable {ι E F G H : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set E} {f : E → F} {g : E → G}

theorem bilinear (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (Q : F →L[ℝ] G →L[ℝ] H) (I : Finset ι) (v : ι → E) :
    EqOn (D I v (fun y => Q (f y) (g y)))
      (fun x => ∑ B ∈ I.powerset, Q (D B v f x) (D (I \ B) v g x)) U := by
  have hc : ContDiffOn ℝ ∞ (fun y => Q (f y) (g y)) U :=
    (Q.contDiff.comp_contDiffOn hf).clm_apply hg
  induction I using Finset.induction_on with
  | empty => intro x _; simp
  | @insert i I hi ih =>
    intro x hx
    have hu := ho.mem_nhds hx
    let T (B : Finset ι) (y : E) := Q (D B v f y) (D (I \ B) v g y)
    have hd (B : Finset ι) := Q.hasFDerivAt_of_bilinear
      (((D_smooth ho hf B v).contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
      (((D_smooth ho hg (I \ B) v).contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
    have hm (B) (_ : B ∈ I.powerset) : DifferentiableAt ℝ (T B) x := (hd B).differentiableAt
    dsimp only
    rw [D_insert ho hc hx v hi,(ih.eventuallyEq_of_mem hu).fderiv_eq,
      Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
    change fderiv ℝ (fun y => ∑ B ∈ I.powerset, T B y) x (v i) = _
    rw [fderiv_fun_sum hm,_root_.sum_apply]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hiB := Finset.notMem_mono (Finset.mem_powerset.mp hB) hi
    have hi' : i ∉ I \ B := fun h => hi (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem _ hiB,Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hi,D_insert ho hg hx v hi',D_insert ho hf hx v hiB]
    exact DFunLike.congr_fun (hd B).fderiv (v i)

end Curvature.Optical.Partition
