import Curvature.Optical.ParallelFrame.ODE

/-!
# Uniqueness and the matrix equation of the transported frame

Lemma 72.8 (`st:fd096-1:frame-evolution`). A competing field is
only required to be smooth and parallel with the stated initial
values. All comparisons use the actual closed time strip.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Heat.Plane (Comparable Mat)
open ParameterODE

def ofMatrix : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem matrix_derivative {s t : ℝ} {M : ℝ → Mat} {B : Mat}
    (h : ∀ i j, HasDerivWithinAt (fun r => M r i j) (B i j) (Icc 0 s) t) :
    HasDerivWithinAt M B (Icc 0 s) t := by
  have hd : HasDerivWithinAt (fun r => fun i j => M r i j) (fun i j => B i j)
      (Icc 0 s) t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (h i)
  exact ofMatrix.hasFDerivAt.comp_hasDerivWithinAt t hd

variable {s Λ : ℝ} {P : ℝ → Comparable Λ} {A : ℝ × X → X →L[ℝ] X}
    {e₀ : X → Basis₂} {e : ℝ → X → Basis₂}

namespace Evolution

variable (d : Evolution s P A e₀ e)
include d

theorem parallel {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) (i : Fin 2) :
    vectorDt s A (fun z => e z.1 z.2 i) (t,x) = 0 := by
  unfold vectorDt
  rw [(d.derivative t ht x i).derivWithin (uniqueDiffOn_Icc d.duration _ ht)]
  exact neg_add_cancel _

theorem unique {v : ℝ × X → X} {i : Fin 2}
    (hv : ContDiffOn ℝ ∞ v (strip s)) (hi : ∀ x, v (0,x) = e₀ x i)
    (hd : ∀ z ∈ strip s, vectorDt s A v z = 0) :
    EqOn v (fun z => e z.1 z.2 i) (strip s) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  have hc : ContinuousOn (fun r => -A (r,x)) (Icc 0 s) :=
    (time_continuous d.connection.continuousOn (mem_univ x)).neg
  have h₀ : e 0 x i = e₀ x i := by rw [d.initial]
  have hw (r) (hr : r ∈ Icc 0 s) :
      HasDerivWithinAt (fun u => v (u,x)) (-(A (r,x) (v (r,x)))) (Icc 0 s) r := by
    have hg : ContDiffOn ℝ ∞ (fun u => v (u,x)) (Icc 0 s) :=
      hv.comp (f := fun u => (u,x)) (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ hu => ⟨hu,mem_univ _⟩)
    rw [← eq_neg_of_add_eq_zero_left (hd (r,x) ⟨hr,mem_univ _⟩)]
    exact (hg.differentiableOn (by simp) _ hr).hasDerivWithinAt
  exact (solve_unique d.duration.le hc (u := fun r => v (r,x)) (hi x) hw ht).trans
    (solve_unique d.duration.le hc (u := fun r => e r x i) h₀
      (fun r hr => d.derivative r hr x i) ht).symm

theorem matrix_entry {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) (i j : Fin 2) :
    HasDerivWithinAt (fun r => matrix e (r,x) i j)
      (-(Tensor.frameMatrix basis (A (t,x)) * matrix e (t,x)) i j) (Icc 0 s) t := by
  have he : (Tensor.frameMatrix basis (A (t,x)) * matrix e (t,x)) i j =
      basis.dualBasis i (A (t,x) (e t x j)) := by
    rw [Matrix.mul_apply]
    simp only [Tensor.frameMatrix_apply,matrix,Tensor.transition_apply]
    exact Tensor.evaluation_sum basis ((basis.dualBasis i).comp (A (t,x)).toLinearMap) (e t x j)
  rw [he,← map_neg]
  exact (basis.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (d.derivative t ht x j)

theorem matrix_ode {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    HasDerivWithinAt (fun r => matrix e (r,x))
      (-(Tensor.frameMatrix basis (A (t,x)) * matrix e (t,x))) (Icc 0 s) t :=
  matrix_derivative (fun i j => d.matrix_entry ht x i j)

theorem matrix_smooth : ContDiffOn ℝ ∞ (matrix e) (strip s) := by
  have h : ContDiffOn ℝ ∞ (fun z => fun i j => matrix e z i j) (strip s) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn (d.smooth j)
  exact ofMatrix.contDiff.comp_contDiffOn h

end Evolution

end Curvature.Optical.ParallelFrame
