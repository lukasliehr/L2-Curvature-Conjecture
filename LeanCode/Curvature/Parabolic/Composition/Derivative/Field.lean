import Curvature.Parabolic.Composition.Transfer
import Curvature.Parabolic.Fourier.Components.Map

/-!
# The derivative field for smooth substitutions

For `sc:parabolic:composition` the jet rows are multipliers. Each
consists of an order-four function and a constant value at the fixed
exterior point. The parameter rows may form an empty family.
-/

open Set Filter MeasureTheory Metric
open scoped Real ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Composition.Derivative
open Sobolev (Domain Hs)
open Sobolev.Product (H4 four_gt contraction contraction_apply contraction_le C244)
local notation "rep" => Hs.realRepresentative

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

theorem eval_contraction (f g : H4 ℝ) (x : X) :
    eval x (contraction f g) = eval x f * eval x g := by
  rw [eval_apply,contraction_apply,RCLike.inner_apply]
  exact mul_comm _ _

/-- The order-four multiplication algebra with its operator norm. -/
def mul : H4 ℝ →L[ℝ] H4 ℝ →L[ℝ] H4 ℝ :=
  IsBoundedBilinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := H4 ℝ) (F := H4 ℝ) (G := H4 ℝ)
    (f := fun z => contraction z.1 z.2)
    { add_left := fun f g h => by
        apply Composition.ext
        intro x
        change eval x (contraction (f+g) h) = eval x (contraction f h + contraction g h)
        rw [map_add,eval_contraction,eval_contraction,eval_contraction,map_add,add_mul]
      add_right := fun f g h => by
        apply Composition.ext
        intro x
        change eval x (contraction f (g+h)) = eval x (contraction f g + contraction f h)
        rw [map_add,eval_contraction,eval_contraction,eval_contraction,map_add,mul_add]
      smul_left := fun a f g => by
        apply Composition.ext
        intro x
        change eval x (contraction (a • f) g) = eval x (a • contraction f g)
        rw [map_smul,eval_contraction,eval_contraction,map_smul,smul_mul_assoc]
      smul_right := fun a f g => by
        apply Composition.ext
        intro x
        change eval x (contraction f (a • g)) = eval x (a • contraction f g)
        rw [map_smul,eval_contraction,eval_contraction,map_smul,mul_smul_comm]
      bound := ⟨max 1 (8*C244),zero_lt_one.trans_le (le_max_left _ _),fun f g =>
        (contraction_le f g).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))⟩ }

theorem mul_value (f g : H4 ℝ) (x : X) : eval x (mul f g) = eval x f * eval x g :=
  eval_contraction f g x

variable {d : ℕ}

def param (i : Fin d) : (Domain d × H4 Z) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def coord (j : Fin 3) : (Domain d × H4 Z) →L[ℝ] H4 ℝ :=
  (Parabolic.map 4 2 (EuclideanSpace.proj j)).comp (ContinuousLinearMap.snd ℝ _ _)

theorem coord_value (j : Fin 3) (v : Domain d × H4 Z) (x : X) :
    eval x (coord j v) = rep v.2 x j :=
  map_value four_gt (EuclideanSpace.proj j) v.2 x

def field (a : Fin d → H4 ℝ) (b : Fin 3 → H4 ℝ) (c : Fin 3 → ℝ) :
    (Domain d × H4 Z) →L[ℝ] H4 ℝ :=
  (∑ i, (param i).smulRight (a i)) +
    ∑ j, (mul (b j) + c j • ContinuousLinearMap.id ℝ _).comp (coord j)

theorem value (a : Fin d → H4 ℝ) (b : Fin 3 → H4 ℝ) (c : Fin 3 → ℝ)
    (v : Domain d × H4 Z) (x : X) :
    rep (field a b c v) x = (∑ i, rep (a i) x * v.1 i) +
      ∑ j, (rep (b j) x + c j) * rep v.2 x j := by
  rw [← eval_apply,field,add_apply,sum_apply,sum_apply,map_add,map_sum,map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · rw [ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul]
    exact mul_comm _ _
  rw [ContinuousLinearMap.comp_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_add,map_smul,mul_value,coord_value,smul_eq_mul,add_mul]
  rfl

private theorem row_smooth {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ∞ω} {U : Set E} {b : E → F} {c : E → ℝ} (L : F →L[ℝ] F →L[ℝ] F)
    (J : W →L[ℝ] F) (hb : ContDiffOn ℝ k b U) (hc : ContDiffOn ℝ k c U) :
    ContDiffOn ℝ k (fun z => (L (b z) + c z • ContinuousLinearMap.id ℝ _).comp J) U := by
  have hm : ContDiffOn ℝ k (fun z => L (b z)) U := L.contDiff.comp_contDiffOn hb
  have hi : ContDiffOn ℝ k (fun z => c z • ContinuousLinearMap.id ℝ F) U :=
    hc.smul contDiffOn_const
  exact (hm.add hi).clm_comp contDiffOn_const

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {U : Set E} {a : E → Fin d → H4 ℝ} {b : E → Fin 3 → H4 ℝ}
    {c : E → Fin 3 → ℝ}
    (ha : ∀ i, ContDiffOn ℝ k (fun z => a z i) U)
    (hb : ∀ j, ContDiffOn ℝ k (fun z => b z j) U)
    (hc : ∀ j, ContDiffOn ℝ k (fun z => c z j) U) :
    ContDiffOn ℝ k (fun z => field (a z) (b z) (c z)) U := by
  unfold field
  refine (ContDiffOn.sum fun i _ => (contDiffOn_const (c := param i)).smulRight (ha i)).add ?_
  exact ContDiffOn.sum fun j _ => row_smooth mul (coord (d := d) j) (hb j) (hc j)

end Curvature.Parabolic.Composition.Derivative
