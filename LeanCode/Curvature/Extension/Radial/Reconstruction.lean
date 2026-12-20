import Curvature.Extension.Radial.Adjoint

/-!
# Recovering third derivatives from two derivatives of the strain

The vector algebra in `sc:ce-radial:profiles`. Here `A l i j k` represents
the third derivative of the k-th component. Only its first three indices
are symmetric. In particular no symmetry of the vector component is used.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace Curvature.Extension.Radial

abbrev FourArray := Spatial → Spatial → Matrix3

private def δ (i j : Spatial) : ℝ := if i = j then 1 else 0

def P (W : FourArray) (l i j k : Spatial) : ℝ := W l i j k + W l j i k - W l k i j

def H (W : FourArray) (i j : Spatial) : ℝ :=
  (∑ k, P W k i j k) - δ i j * (∑ p, ∑ k, P W k p p k) / 4

def S (z : X) (W : FourArray) (k : Spatial) : ℝ :=
  ∑ l, ∑ i, ∑ j, z l * z i * z j *
    (P W l i j k + δ j k * H W l i + δ i k * H W l j - δ i j * H W l k)

def unitFour (μ ν m n : Spatial) : FourArray := fun a b => Matrix.of fun i j =>
  if n = j then if m = i then if ν = b then if μ = a then 1 else 0 else 0 else 0 else 0

def coefficients (z : X) (k μ ν : Spatial) : Matrix3 :=
  Matrix.of fun i j => S z (unitFour μ ν i j) k

def T (z : X) (k μ ν : Spatial) : Matrix3 := project (coefficients z k μ ν)

theorem T_symm (z : X) (k μ ν : Spatial) : (T z k μ ν).IsSymm := project_symm _

theorem T_trace (z : X) (k μ ν : Spatial) : (T z k μ ν).trace = 0 := project_trace _

@[fun_prop] theorem S_smooth (W : FourArray) (k : Spatial) : ContDiff ℝ ∞ (fun z => S z W k) := by
  unfold S
  fun_prop

theorem T_smooth (k μ ν i j : Spatial) : ContDiff ℝ ∞ (fun z => T z k μ ν i j) := by
  simp only [T, project, coefficients, Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
  split <;> fun_prop

private theorem P_add (U V : FourArray) (l i j k : Spatial) :
    P (U + V) l i j k = P U l i j k + P V l i j k := by
  simp only [P, Pi.add_apply, Matrix.add_apply]
  ring

private theorem P_smul (t : ℝ) (U : FourArray) (l i j k : Spatial) :
    P (t • U) l i j k = t * P U l i j k := by
  simp only [P, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem H_add (U V : FourArray) (i j : Spatial) : H (U + V) i j = H U i j + H V i j := by
  simp only [H, P_add, sum_add_distrib]
  ring

private theorem H_smul (t : ℝ) (U : FourArray) (i j : Spatial) : H (t • U) i j = t * H U i j := by
  simp only [H, P_smul, ← mul_sum]
  ring

def Slinear (z : X) (k : Spatial) : FourArray →ₗ[ℝ] ℝ where
  toFun W := S z W k
  map_add' U V := by
    simp only [S, P_add, H_add, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  map_smul' t U := by
    simp only [S, P_smul, H_smul, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem unit_expansion (W : FourArray) :
    (∑ μ, ∑ ν, ∑ i, ∑ j, W μ ν i j • unitFour μ ν i j) = W := by
  ext a b m n
  simp [Finset.sum_apply, Matrix.sum_apply, unitFour, mul_ite]

theorem S_expansion (z : X) (W : FourArray) (k : Spatial) :
    (∑ μ, ∑ ν, matrixPair (coefficients z k μ ν) (W μ ν)) = S z W k := by
  have he := congrArg (Slinear z k) (unit_expansion W)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  simp only [matrixPair, coefficients, Matrix.of_apply, mul_comm (S z _ k)]
  exact he

/-- The Hessian of the normalized divergence before eliminating the trace. -/
def normalizedTrace (A : FourArray) (i j : Spatial) : ℝ := (A i j).trace / 3

section Algebra

variable {A W : FourArray}
    (h12 : ∀ l i j k, A l i j k = A i l j k)
    (h23 : ∀ l i j k, A l i j k = A l j i k)
    (hW : ∀ l i, W l i = project (A l i))

include hW in
private theorem W_eq (l i j k : Spatial) :
    W l i j k = (A l i j k + A l i k j) / 2 - δ j k * normalizedTrace A l i := by
  simp [hW, project, δ, normalizedTrace, ite_mul]

include h23 hW in
theorem P_eq (l i j k : Spatial) :
    P W l i j k = A l i j k - δ j k * normalizedTrace A l i -
      δ i k * normalizedTrace A l j + δ i j * normalizedTrace A l k := by
  rw [P, W_eq hW, W_eq hW, W_eq hW, h23 l j i k, h23 l k i j, h23 l k j i]
  ring

include h12 in
private theorem trace_symm (i j : Spatial) :
    normalizedTrace A i j = normalizedTrace A j i := by
  rw [normalizedTrace, normalizedTrace, show A i j = A j i by ext m n; exact h12 _ _ _ _]

include h12 h23 hW in
theorem P_contraction (i j : Spatial) :
    (∑ k, P W k i j k) = normalizedTrace A i j + δ i j * ∑ k, normalizedTrace A k k := by
  have ha (k : Spatial) : A k i j k = A i j k k := (h12 _ _ _ _).trans (h23 _ _ _ _)
  have ht : (∑ k, A i j k k) = 3 * normalizedTrace A i j := by
    change (A i j).trace = 3 * ((A i j).trace / 3)
    ring
  have hd (a b : Spatial) : (∑ k, δ a k * normalizedTrace A k b) = normalizedTrace A a b := by
    simp [δ, ite_mul]
  simp only [P_eq h23 hW, ha, sum_add_distrib, sum_sub_distrib, ht, hd, ← mul_sum]
  rw [trace_symm h12 j i]
  ring

include h12 h23 hW in
theorem H_eq (i j : Spatial) : H W i j = normalizedTrace A i j := by
  have ht : (∑ p, ∑ k, P W k p p k) = 4 * ∑ k, normalizedTrace A k k := by
    simp only [P_contraction h12 h23 hW, δ, if_true, one_mul, sum_add_distrib, sum_const,
      card_univ, Spatial, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [H, ht, P_contraction h12 h23 hW]
  ring

include h12 h23 hW in
theorem S_eq (z : X) (k : Spatial) :
    S z W k = ∑ l, ∑ i, ∑ j, z l * z i * z j * A l i j k := by
  unfold S
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [P_eq h23 hW, H_eq h12 h23 hW]
  ring

end Algebra

/-- Contracting the symmetric trace-free coefficients against the two
derivatives of the strain gives precisely the third directional derivative. -/
theorem reconstruct (z : X) (k : Spatial) (A W : FourArray)
    (h12 : ∀ l i j k, A l i j k = A i l j k)
    (h23 : ∀ l i j k, A l i j k = A l j i k)
    (hW : ∀ l i, W l i = project (A l i)) :
    (∑ μ, ∑ ν, matrixPair (T z k μ ν) (W μ ν)) = ∑ l, ∑ i, ∑ j, z l * z i * z j * A l i j k := by
  rw [← S_eq h12 h23 hW, ← S_expansion]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [matrixPair_comm, T, hW,
    matrixPair_project (project_symm _) (project_trace _), matrixPair_comm]

end Curvature.Extension.Radial
