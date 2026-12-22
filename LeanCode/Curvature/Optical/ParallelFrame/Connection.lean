import Curvature.Optical.ParallelFrame.Evolution
import Curvature.Optical.SectionCurl

/-!
# Parallelism and metric compatibility in the tensor convention

For `st:fd096-1:frame-evolution` compute the actual time derivative on
one upper slot and on the two lower slots of the metric. In both
cases the coordinate formula uses derivatives within the closed
time interval, without taking two-sided derivatives at its ends.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂ basis SlabField)
open Sharp.Frame.SlabField (vector coordinate)
open Heat.Plane (Comparable)
open SectionCurl (Dt)

variable {s Λ t : ℝ} {x : X} {A : ℝ × X → X →L[ℝ] X}

theorem dt_vector (hs : 0 < s) (ht : t ∈ Icc 0 s) (A : ℝ × X → X →L[ℝ] X)
    {u : ℝ × X → X} {v : X} (hd : HasDerivWithinAt (fun r => u (r,x)) v (Icc 0 s) t) :
    Tensor.vectorEquiv X (Dt (Icc 0 s) A (vector u) (t,x)) = v + A (t,x) (u (t,x)) := by
  apply (Tensor.vectorEquiv X).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply (Tensor.components basis 1 0).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [Dt,LinearEquiv.apply_symm_apply,Tensor.covar_apply]
  simp only [Matrix.of_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,sub_zero,
    Fin.sum_univ_one,Tensor.frameMatrix_apply,Sharp.Frame.Spatial.array,vector,
    Tensor.vector_components,Function.update_self,map_add]
  have h : HasDerivWithinAt (fun r => basis.dualBasis (i 0) (u (r,x)))
      (basis.dualBasis (i 0) v) (Icc 0 s) t :=
    (basis.dualBasis (i 0)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hd
  rw [h.derivWithin (uniqueDiffOn_Icc hs _ ht)]
  rw [Pi.add_apply,Tensor.vector_components,Tensor.vector_components]
  exact congrArg (basis.dualBasis (i 0) v + ·) (Tensor.evaluation_sum basis
    ((basis.dualBasis (i 0)).comp (A (t,x)).toLinearMap) (u (t,x)))

theorem dt_coordinate (hs : 0 < s) (ht : t ∈ Icc 0 s) (A : ℝ × X → X →L[ℝ] X)
    (x : X) (i : Fin 2) :
    Tensor.vectorEquiv X (Dt (Icc 0 s) A (coordinate i) (t,x)) = A (t,x) (basis i) :=
  (dt_vector hs ht A (u := fun _ => basis i) (x := x)
    (hasDerivWithinAt_const _ _ _)).trans (zero_add _)

theorem dt_metric (hs : 0 < s) (ht : t ∈ Icc 0 s) {γ : ℝ × X → Chart.Form X}
    (h : ∀ v w : X, HasDerivWithinAt (fun r => γ (r,x) v w)
      (γ (t,x) (A (t,x) v) w + γ (t,x) v (A (t,x) w)) (Icc 0 s) t) :
    Dt (Icc 0 s) A (fun z => Tensor.ofBilinear (γ z).toBilinForm) (t,x) = 0 := by
  apply (Tensor.components basis 0 2).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [Dt,LinearEquiv.apply_symm_apply,map_zero,Pi.zero_apply,Tensor.covar_apply,
    Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero,Fin.sum_univ_two]
  simp only [Matrix.of_apply,Sharp.Frame.Spatial.array,Tensor.components_eq_evaluate,
    Tensor.ofBilinear_apply,ContinuousLinearMap.toBilinForm_apply,Function.comp_apply,
    Function.update_self,Function.update_of_ne (by decide : (1:Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0:Fin 2) ≠ 1),Tensor.frameMatrix_apply,
    Basis.dualBasis_apply]
  rw [(h (basis (j 0)) (basis (j 1))).derivWithin (uniqueDiffOn_Icc hs _ ht)]
  apply sub_eq_zero.mpr
  congr 1
  · conv_lhs => rw [← basis.sum_repr (A (t,x) (basis (j 0)))]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  · conv_lhs => rw [← basis.sum_repr (A (t,x) (basis (j 1)))]
    simp only [map_sum,map_smul,smul_eq_mul]

namespace Evolution

variable {P : ℝ → Comparable Λ} {e₀ : X → Basis₂} {e : ℝ → X → Basis₂}
    (d : Evolution s P A e₀ e)
include d

theorem dt_zero (ht : t ∈ Icc 0 s) (x : X) (i : Fin 2) :
    Dt (Icc 0 s) A (vector (fun z => e z.1 z.2 i)) (t,x) = 0 := by
  apply (Tensor.vectorEquiv X).injective
  rw [dt_vector d.duration ht A (d.derivative _ ht x i),map_zero,neg_add_cancel]

theorem unique_dt {u : ℝ × X → X} {i : Fin 2}
    (hu : ContDiffOn ℝ ∞ u (strip s)) (hi : ∀ x, u (0,x) = e₀ x i)
    (hd : ∀ z ∈ strip s, Dt (Icc 0 s) A (vector u) z = 0) :
    EqOn u (fun z => e z.1 z.2 i) (strip s) := by
  refine d.unique hu hi ?_
  rintro ⟨t,x⟩ ⟨ht,_⟩
  have hh : ContDiffOn ℝ ∞ (fun r => u (r,x)) (Icc 0 s) :=
    hu.comp (f := fun r => (r,x)) (contDiffOn_id.prodMk contDiffOn_const)
      fun _ hr => ⟨hr,mem_univ _⟩
  have he := dt_vector d.duration ht A (u := u) (x := x)
    (hh.differentiableOn (by simp) _ ht).hasDerivWithinAt
  rw [hd _ ⟨ht,mem_univ _⟩,map_zero] at he
  exact he.symm

end Evolution

end Curvature.Optical.ParallelFrame
