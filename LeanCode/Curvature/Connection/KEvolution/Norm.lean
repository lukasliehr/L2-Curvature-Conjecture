import Curvature.Connection.Cartan
import Curvature.Geometry.Current.Product

/-!
# Time derivative of the squared second-form norm

For `st:connection:k-evolution`, both corrections from the moving
spatial slots vanish. Apply skew symmetry to each column and then
to each row, keeping the other index fixed.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

private theorem skew_sum (Q : Rotation) (hQ : ∀ i j, Q i j = -Q j i) (v : Fin 3 → ℝ) :
    (∑ i, v i * ∑ l, Q l i * v l) = 0 := by
  have he : (∑ i, ∑ l, v i * (Q l i * v l)) = -(∑ i, ∑ l, v i * (Q l i * v l)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hQ i j]
    ring
  simp only [Finset.mul_sum]
  linarith only [he]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem q_skew (p : M) (i j : Fin 3) : C.q p i j = -C.q p j i :=
  (C.skew_entries p (C.e 0 p)).2.1 i j

theorem k_contraction (p : M) :
    (∑ i, ∑ j, C.k i j p * C.nablaTk i j p) =
      ∑ i, ∑ j, C.k i j p * C.T (C.k i j) p := by
  have h₁ : (∑ i, ∑ j, C.k i j p * ∑ l, C.q p l i * C.k l j p) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => skew_sum (C.q p) (C.q_skew p) (fun i => C.k i j p)
  have h₂ : (∑ i, ∑ j, C.k i j p * ∑ l, C.q p l j * C.k i l p) = 0 :=
    Finset.sum_eq_zero fun i _ => skew_sum (C.q p) (C.q_skew p) (fun j => C.k i j p)
  simp only [nablaTk,mul_sub,Finset.sum_sub_distrib,h₁,h₂,sub_zero]

theorem T_normSqK (p : M) :
    C.T C.normSqK p = 2 * ∑ i, ∑ j, C.k i j p * C.nablaTk i j p := by
  let f := fun i j (x : M) => C.k i j x * C.k i j x
  let w := C.e 0 p
  have h (i j : Fin 3) : MDifferentiableAt I 𝓘(ℝ,ℝ) (f i j) p :=
    ((C.smooth_k i j).mul (C.smooth_k i j)).mdifferentiable p
  have h₁ (i) := Current.derivative_sum (h i) w
  have h₂ := (Current.derivative_sum (f := fun i x => ∑ j, f i j x) (fun i => (h₁ i).1) w).2
  rw [C.k_contraction]
  have hf : C.normSqK = fun q => ∑ i, ∑ j, f i j q := by
    funext q
    simp only [normSqK,sq,f]
  rw [hf]
  simp only [T,D]
  refine h₂.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (h₁ i).2.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f w
  have hd := (C.smooth_k i j).mdifferentiable p
  rw [mvfderiv_fun_mul hd hd,add_apply,smul_apply,smul_eq_mul]
  ring

end Curvature.Connection.Setting
