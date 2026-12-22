import Curvature.Geometry.InverseMetric
import Curvature.LinearAlgebra.Diagonal
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lengths of covectors with values in an inner product space

Pointwise algebra for `st:fm160-1:weak-calculus`. A positive form on `ℝᵈ` pairs covectors
through the inverse matrix `g^{ij}`. The values lie in any real inner product space. For
values in `ℂ` this is the real part of the Hermitian pairing. In an orthonormal frame the
pairing is the Euclidean one, which gives the Cauchy-Schwarz and triangle inequalities. The
quotient `Re⟨A,U⟩ / (|U|² + δ²)^{1/2}` has length at most `|A|`.
-/

open Module Set
open scoped ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form gram)
open Sobolev (Domain axis)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Form (Domain d)}

/-- The coordinate basis. -/
abbrev axes (d : ℕ) : Basis (Fin d) ℝ (Domain d) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

theorem axes_apply (i : Fin d) : axes d i = axis i := by simp [axis]

theorem norm_axis (i : Fin d) : ‖(axis i : Domain d)‖ = 1 := by simp [axis]

theorem sum_axis (v : Domain d) : ∑ i, v i • axis i = v := by
  have h := (axes d).sum_repr v
  simp only [axes_apply] at h
  exact h

/-- A linear map is determined by its values on the axes. -/
theorem apply_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : Domain d →L[ℝ] G) (v : Domain d) : L v = ∑ i, v i • L (axis i) := by
  conv_lhs => rw [← sum_axis v]
  simp only [map_sum,map_smul]

theorem opNorm_le_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : Domain d →L[ℝ] G) : ‖L‖ ≤ ∑ i, ‖L (axis i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [apply_eq_sum L v,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

/-- A symmetric positive definite form. -/
structure Positive (B : Form (Domain d)) : Prop where
  symm : ∀ u v, B u v = B v u
  pos : ∀ v ≠ 0, 0 < B v v

/-- The inverse matrix `g^{ij}` of a form. -/
def inv (B : Form (Domain d)) (i j : Fin d) : ℝ := (gram B (axes d))⁻¹ i j

/-- The metric pairing of two covectors, `g^{ij} ⟪U_i,W_j⟫`. -/
def pair (B : Form (Domain d)) (U W : Domain d →L[ℝ] F) : ℝ :=
  ∑ i, ∑ j, inv B i j * ⟪U (axis i),W (axis j)⟫

/-- The metric length of a covector. -/
def length (B : Form (Domain d)) (U : Domain d →L[ℝ] F) : ℝ := √(pair B U U)

/-- The metric pairing of two tensors of rank two, `g^{ab} g^{ij} ⟪A_{ai},C_{bj}⟫`. -/
def pair₂ (B : Form (Domain d)) (A C : Domain d →L[ℝ] Domain d →L[ℝ] F) : ℝ :=
  ∑ a, ∑ b, inv B a b * pair B (A (axis a)) (C (axis b))

/-- The metric length of a tensor of rank two. -/
def length₂ (B : Form (Domain d)) (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : ℝ := √(pair₂ B A A)

/-- The Hermitian pairing of complex covectors, linear in the first argument. -/
def herm (B : Form (Domain d)) (U W : Domain d →L[ℝ] ℂ) : ℂ :=
  ∑ i, ∑ j, (inv B i j : ℂ) * (U (axis i) * conj (W (axis j)))

/-- The real pairing of complex covectors is the real part of the Hermitian pairing. -/
theorem re_herm (B : Form (Domain d)) (U W : Domain d →L[ℝ] ℂ) : (herm B U W).re = pair B U W := by
  simp only [herm,pair,Complex.re_sum,Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm,Complex.inner,mul_comm (U (axis i))]

section Frame

variable {b : Basis (Fin d) ℝ (Domain d)}

theorem Positive.exists_frame (hB : Positive B) :
    ∃ b : Basis (Fin d) ℝ (Domain d), Observer.OrthoFrame B.toBilinForm b :=
  exists_ortho_frame (B := B.toBilinForm) hB.symm hB.pos finrank_euclideanSpace_fin

/-- The inverse matrix in terms of an orthonormal frame. -/
theorem inv_frame (hb : Observer.OrthoFrame B.toBilinForm b) (i j : Fin d) :
    inv B i j = ∑ a, b a i * b a j := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i a => b a i
  have h : M.transpose * (gram B (axes d) * M) = 1 := by
    ext a c
    rw [Matrix.one_apply,← hb a c]
    change _ = B (b a) (b c)
    conv_rhs => rw [← sum_axis (b a),← sum_axis (b c)]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.transpose_apply,Chart.gram_apply,axes_apply,Finset.mul_sum,M,Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [mul_eq_one_comm,Matrix.mul_assoc] at h
  rw [inv,Matrix.inv_eq_right_inv h,Matrix.mul_apply]
  rfl

/-- The pairing in an orthonormal frame. -/
theorem pair_frame (hb : Observer.OrthoFrame B.toBilinForm b) (U W : Domain d →L[ℝ] F) :
    pair B U W = ∑ a, ⟪U (b a),W (b a)⟫ := by
  have h (a : Fin d) : ⟪U (b a),W (b a)⟫ = ∑ i, ∑ j, b a i * b a j * ⟪U (axis i),W (axis j)⟫ := by
    rw [apply_eq_sum U,apply_eq_sum W,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
  simp_rw [h,pair,inv_frame hb]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _

theorem pair₂_frame (hb : Observer.OrthoFrame B.toBilinForm b)
    (A C : Domain d →L[ℝ] Domain d →L[ℝ] F) :
    pair₂ B A C = ∑ a, pair B (A (b a)) (C (b a)) := by
  have h (a : Fin d) : pair B (A (b a)) (C (b a)) =
      ∑ i, ∑ j, b a i * b a j * pair B (A (axis i)) (C (axis j)) := by
    simp_rw [pair_frame hb]
    simp_rw [apply_eq_sum A (b a),apply_eq_sum C (b a),sum_apply,smul_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm
  simp_rw [h,pair₂,inv_frame hb]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _

/-- The values of a covector in a frame, with the Euclidean square sum. -/
def values (b : Basis (Fin d) ℝ (Domain d)) :
    (Domain d →L[ℝ] F) →ₗ[ℝ] PiLp 2 (fun _ : Fin d => F) where
  toFun U := WithLp.toLp 2 fun a => U (b a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_values (hb : Observer.OrthoFrame B.toBilinForm b) (U W : Domain d →L[ℝ] F) :
    pair B U W = ⟪values b U,values b W⟫ := by
  rw [pair_frame hb,PiLp.inner_apply]
  rfl

theorem length_values (hb : Observer.OrthoFrame B.toBilinForm b) (U : Domain d →L[ℝ] F) :
    length B U = ‖values b U‖ := by
  rw [length,pair_values hb,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

end Frame

namespace Positive

variable (hB : Positive B) (U W : Domain d →L[ℝ] F)
include hB

theorem pair_symm : pair B U W = pair B W U := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [pair_values hb,pair_values hb,real_inner_comm]

theorem inv_symm (i j : Fin d) : inv B i j = inv B j i := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [inv_frame hb,inv_frame hb]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem pair_nonneg : 0 ≤ pair B U U := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [pair_values hb]
  exact real_inner_self_nonneg

theorem length_sq : length B U ^ 2 = pair B U U := Real.sq_sqrt (hB.pair_nonneg U)

/-- The Cauchy-Schwarz inequality. -/
theorem abs_pair_le : |pair B U W| ≤ length B U * length B W := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [pair_values hb,length_values hb,length_values hb]
  exact abs_real_inner_le_norm _ _

theorem length_add_le : length B (U + W) ≤ length B U + length B W := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [length_values hb,length_values hb,length_values hb,map_add]
  exact norm_add_le _ _

theorem abs_length_sub_le : |length B U - length B W| ≤ length B (U - W) := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [length_values hb,length_values hb,length_values hb,map_sub]
  exact abs_norm_sub_norm_le _ _

theorem length_eq_zero : length B U = 0 ↔ U = 0 := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [length_values hb,norm_eq_zero]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  refine ContinuousLinearMap.coe_injective (b.ext fun a => ?_)
  exact congrArg (fun z : PiLp 2 (fun _ : Fin d => F) => z a) h

theorem pair₂_nonneg (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : 0 ≤ pair₂ B A A := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [pair₂_frame hb]
  exact Finset.sum_nonneg fun a _ => hB.pair_nonneg _

end Positive

/-- The covector `v ↦ ⟨A(v),U⟩ / (|U|² + δ²)^{1/2}`. For `δ = 0` it vanishes where `U` does. -/
def slope (B : Form (Domain d)) (A : Domain d →L[ℝ] Domain d →L[ℝ] F) (U : Domain d →L[ℝ] F)
    (δ : ℝ) : Domain d →L[ℝ] ℝ :=
  (√(pair B U U + δ ^ 2))⁻¹ • ∑ i, ∑ j, inv B i j •
    (innerSL ℝ (U (axis j))).comp ((ContinuousLinearMap.apply ℝ F (axis i)).comp A)

theorem slope_apply (A : Domain d →L[ℝ] Domain d →L[ℝ] F) (U : Domain d →L[ℝ] F) (δ : ℝ)
    (v : Domain d) : slope B A U δ v = pair B (A v) U / √(pair B U U + δ ^ 2) := by
  rw [slope,smul_apply,smul_eq_mul,inv_mul_eq_div]
  congr 1
  simp only [sum_apply,smul_apply,smul_eq_mul,pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact real_inner_comm _ _

/-- The bound of the slope in one direction. -/
theorem Positive.slope_direction (hB : Positive B) (A : Domain d →L[ℝ] Domain d →L[ℝ] F)
    (U : Domain d →L[ℝ] F) (δ : ℝ) (v : Domain d) : |slope B A U δ v| ≤ length B (A v) := by
  rw [slope_apply,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ((hB.abs_pair_le _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _)))
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The slope is at most the length of the tensor. -/
theorem Positive.slope_le (hB : Positive B) (A : Domain d →L[ℝ] Domain d →L[ℝ] F)
    (U : Domain d →L[ℝ] F) (δ : ℝ) : length B (slope B A U δ) ≤ length₂ B A := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  refine Real.sqrt_le_sqrt ?_
  rw [pair_frame hb,pair₂_frame hb]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,← hB.length_sq]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB.slope_direction A U δ (b a)) 2

section Bounds

/-- The sum of the absolute values of the inverse entries controls the length. -/
theorem pair_le (B : Form (Domain d)) (U W : Domain d →L[ℝ] F) :
    |pair B U W| ≤ (∑ i, ∑ j, |inv B i j|) * (‖U‖ * ‖W‖) := by
  have h (V : Domain d →L[ℝ] F) (i : Fin d) : ‖V (axis i)‖ ≤ ‖V‖ := by
    simpa only [norm_axis,mul_one] using V.le_opNorm (axis i)
  rw [pair,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h U i) (h W j) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)

theorem length_le (B : Form (Domain d)) (U : Domain d →L[ℝ] F) :
    length B U ≤ √(∑ i, ∑ j, |inv B i j|) * ‖U‖ := by
  have hs : 0 ≤ ∑ i, ∑ j, |inv B i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [length,← Real.sqrt_sq (norm_nonneg U),← Real.sqrt_mul hs,sq]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (pair_le B U U))

end Bounds

end Curvature.Restart.Completed
