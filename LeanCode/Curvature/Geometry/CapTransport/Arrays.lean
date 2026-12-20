import Curvature.Measure.Coarea
import Curvature.Tensor.Derivative.Second

/-!
# Mixed arrays on open extensions

Lemma 137.7 (`st:zp-s208:cap-jets`). The index at the front of the
covariant group is always the new derivative slot. The group acted on
by `covar` includes all earlier derivative slots.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Cap

open Tensor Chart

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {U : Set E}

/-- Smoothness is imposed entry by entry on the common open set. -/
def SmoothArray (A : E → Entries ι r s) (U : Set E) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U

def partials (A : E → Entries ι r s) (x v : E) : Entries ι r s :=
  Matrix.of fun i j => fderiv ℝ (fun y => A y i j) x v

def corrected (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s) (x v : E) :
    Entries ι r s :=
  covar (frameMatrix b (christoffel G x v)) (A x) (partials A x v)

def advance (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s) (x : E) :
    Entries ι r (s + 1) :=
  Matrix.of fun i j => corrected b G A x (b (j 0)) i (Fin.tail j)

def iterate (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s) :
    (k : ℕ) → E → Entries ι r (s + k)
  | 0 => A
  | k + 1 => advance b G (iterate b G A k)

theorem corrected_apply (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s)
    (x v : E) (i : Fin r → ι) (j : Fin s → ι) :
    corrected b G A x v i j =
      fderiv ℝ (fun y => A y i j) x v +
      (∑ a, ∑ k, b.dualBasis (i a) (christoffel G x v (b k)) *
        A x (Function.update i a k) j) -
      ∑ a, ∑ k, b.dualBasis k (christoffel G x v (b (j a))) *
        A x i (Function.update j a k) := by
  simp only [corrected, covar_apply, partials, frameMatrix_apply, Matrix.of_apply]

def directionForm (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s)
    (x : E) (i : Fin r → ι) (j : Fin s → ι) : Dual ℝ E where
  toFun v := corrected b G A x v i j
  map_add' u v := by
    simp only [corrected_apply, map_add, add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' t v := by
    simp only [corrected_apply, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, mul_add, Finset.mul_sum, mul_assoc]

variable [FiniteDimensional ℝ E] {G : E → Form E} {A : E → Entries ι r s}

theorem SmoothArray.advance (hA : SmoothArray A U) (hG : IsMetricOn G U) (b : Basis ι ℝ E) :
    SmoothArray (Cap.advance b G A) U := by
  letI := FiniteDimensional.complete ℝ E
  intro i j
  have hc (k l : ι) : ContDiffOn ℝ ∞
      (fun x => b.dualBasis k (christoffel G x (b (j 0)) (b l))) U :=
    (b.dualBasis k).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hG.smooth_christoffel.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  simp only [Cap.advance, Matrix.of_apply, corrected_apply]
  refine ContDiffOn.sub (ContDiffOn.add ?_ ?_) ?_
  · exact ((hA i _).fderiv_of_isOpen hG.isOpen (by simp)).clm_apply contDiffOn_const
  · exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun k _ => (hc _ _).mul (hA _ _)
  · exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun k _ => (hc _ _).mul (hA _ _)

theorem SmoothArray.iterate (hA : SmoothArray A U) (hG : IsMetricOn G U)
    (b : Basis ι ℝ E) (k : ℕ) : SmoothArray (Cap.iterate b G A k) U := by
  induction k with
  | zero => exact hA
  | succ k ih => exact ih.advance hG b

omit [FiniteDimensional ℝ E] in
private theorem product_smooth {α : Type*} (t : Finset α) {f : α → E → ℝ}
    (h : ∀ i ∈ t, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ t, f i x) U := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem SmoothArray.act (hA : SmoothArray A U) (b : Basis ι ℝ E)
    {P Q : E → Lin E E} (hP : ContDiffOn ℝ ∞ P U) (hQ : ContDiffOn ℝ ∞ Q U) :
    SmoothArray (fun x => Tensor.act (frameMatrix b (P x)) (frameMatrix b (Q x)) (A x)) U := by
  intro i j
  simp only [act_apply, frameMatrix_apply]
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ContDiffOn.mul (ContDiffOn.mul ?_ ?_) (hA k l)
  · exact product_smooth _ fun a _ =>
      (b.dualBasis (i a)).toContinuousLinearMap.contDiff.comp_contDiffOn
        (hP.clm_apply contDiffOn_const)
  · exact product_smooth _ fun a _ =>
      (b.dualBasis (l a)).toContinuousLinearMap.contDiff.comp_contDiffOn
        (hQ.clm_apply contDiffOn_const)

end Curvature.Cap
