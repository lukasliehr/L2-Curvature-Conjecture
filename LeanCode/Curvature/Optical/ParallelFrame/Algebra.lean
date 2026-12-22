import Curvature.Geometry.Optical.Trace
import Curvature.Geometry.ObserverComparison.Vectors
import Curvature.Analysis.MatrixEstimates
import Curvature.Sharp.Frame.Time.Basic

/-!
# Comparing array entries with intrinsic section norms

For `st:fd096-1:frame-evolution` the transported columns are
orthonormal in the section metric. Expand in those columns to
compare the intrinsic tensor length to the two coordinate
derivatives. In dimension two the determinant formula gives
a density estimate directly.
-/

open Filter Module Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Heat.Plane (Comparable Mat)
open Sobolev (axis)

theorem frobenius_le {M : Mat} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |M i j| ≤ b) :
    ‖M‖ ≤ 2*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frobenius_norm_sq]
  refine (Finset.sum_le_sum (g := fun _ => ∑ _ : Fin 2, b^2) fun i _ =>
    Finset.sum_le_sum fun j _ => ?_).trans_eq ?_
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  simp
  ring

theorem entry_le (M : Mat) (i j : Fin 2) : |M i j| ≤ ‖M‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun a => (M i a)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun a => ∑ b, (M a b)^2) (fun _ _ => by positivity) (Finset.mem_univ i))

def length {Λ : ℝ} (P : Comparable Λ) (x : X) (F : Tensor X 0 2) :=
  Tensor.metricNorm (P.riemannian.flat x) F

theorem component (b : Basis₂) (F : Tensor X 0 2) (i j : Fin 2) :
    Tensor.components b 0 2 F (Fin.elim0,![i,j]) = bilinear F (b i) (b j) := by
  rw [Tensor.components_eq_evaluate, Subsingleton.elim (b.dualBasis ∘ Fin.elim0) Fin.elim0]
  change value F _ = _
  rw [value_two]
  rfl

variable {Λ : ℝ} {P : Comparable Λ} {x : X} {e : Basis₂}
    (ho : Observer.OrthoFrame (P.g x).toBilinForm e)

include ho

theorem length_sq (F : Tensor X 0 2) :
    length P x F ^ 2 = ∑ i, ∑ j, bilinear F (e i) (e j) ^ 2 := by
  have he (i j) : P.riemannian.flat x (e i) (e j) = if i = j then 1 else 0 := ho i j
  have hh : Tensor.metricPair (P.riemannian.flat x) 0 2 F F =
      ∑ i, ∑ j, bilinear F (e i) (e j) ^ 2 := by
    rw [Tensor.metricPair_ortho he,Bochner.sum_rank_two]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    exact congrArg₂ (· * ·) (component e F i j) (component e F i j)
  rw [length,Tensor.metricNorm,hh]
  exact Real.sq_sqrt (by positivity)

theorem length_smul (F : Tensor X 0 2) (c : ℝ) :
    length P x (c • F) = |c| * length P x F := by
  have he (i j) : P.riemannian.flat x (e i) (e j) = if i = j then 1 else 0 := ho i j
  exact (Tensor.metricNorm_properties he F F c).2.2

private theorem slot_sq (F : Tensor X 0 2) (u v : X) :
    bilinear F u v ^ 2 ≤ length P x F ^ 2 * (P.g x u u * P.g x v v) := by
  have hb : bilinear F u v = ∑ ij : Fin 2 × Fin 2,
      bilinear F (e ij.1) (e ij.2) * (e.repr u ij.1 * e.repr v ij.2) := by
    conv_lhs => rw [← e.sum_repr u,← e.sum_repr v]
    simp only [Fintype.sum_prod_type,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hb]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  have h (v : X) : P.g x v v = ∑ i, (e.repr v i)^2 := ho.squared v
  simp only [length_sq ho,h,Fintype.sum_prod_type,mul_pow]
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private theorem axis_length (i : Fin 2) : 0 ≤ P.g x (axis i) (axis i) ∧
    P.g x (axis i) (axis i) ≤ Λ := by
  have he : P.g x (axis i) (axis i) = ∑ j, (e.repr (axis i) j)^2 := ho.squared _
  exact ⟨he.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _,
    by simpa using (P.bounds x (axis i)).2⟩

theorem section_entry (F : Tensor X 0 2) (i j : Fin 2) :
    |bilinear F (axis i) (axis j)| ≤ Λ * length P x F := by
  have := P.pos
  have hl : 0 ≤ length P x F := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_comm (Λ^2)]
  exact (slot_sq ho F _ _).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul (axis_length ho i).2 (axis_length ho j).2 (axis_length ho j).1
      P.pos.le).trans_eq (sq Λ).symm) (sq_nonneg _))

theorem raised_column {F : Tensor X 0 2} {A : X →L[ℝ] X}
    (ha : ∀ v w : X, P.g x (A v) w = bilinear F v w) (i : Fin 2) :
    ‖A (e i)‖ ≤ Λ * length P x F := by
  have hl : 0 ≤ length P x F := Real.sqrt_nonneg _
  have := P.pos
  have h : P.g x (A (e i)) (A (e i)) ≤ length P x F^2 := by
    have hc (j) : e.repr (A (e i)) j = bilinear F (e i) (e j) :=
      (ho.coord _ _).symm.trans (ha _ _)
    rw [length_sq ho,show P.g x (A (e i)) (A (e i)) = _ from ho.squared (A (e i))]
    simp only [hc]
    exact Finset.single_le_sum (f := fun i => ∑ j, bilinear F (e i) (e j)^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact ((inv_mul_le_iff₀ P.pos).mp ((P.bounds x _).1.trans h)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [P.one_le]) (sq_nonneg _))

theorem metric_entry (i j : Fin 2) : |P.matrix x i j| ≤ Λ := by
  apply le_of_sq_le_sq _ P.pos.le
  rw [sq_abs,sq Λ]
  exact (ho.cauchy (axis i) (axis j)).trans
    (mul_le_mul (axis_length ho i).2 (axis_length ho j).2 (axis_length ho j).1 P.pos.le)

theorem density_le : |P.ρ x - 1| ≤ (2*Λ+1)*‖P.matrix x - 1‖ := by
  let G := P.matrix x
  have hdet : |P.ρ x - 1| ≤ |G.det - 1| := by
    rw [show G.det = _ from (P.density_sq x).symm,
      show P.ρ x ^ 2 - 1 = (P.ρ x - 1)*(P.ρ x + 1) by ring,abs_mul,
      abs_of_pos (add_pos (P.density_pos x) zero_lt_one)]
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (P.density_pos x).le)
  have he : G.det - 1 = (G 0 0 - 1) * G 1 1 + (G 1 1 - 1) - G 0 1 * G 1 0 := by
    rw [Matrix.det_fin_two]
    ring
  have hd (i : Fin 2) : |G i i - 1| ≤ ‖G - 1‖ := by simpa using entry_le (G - 1) i i
  have hc : |G 0 1| ≤ ‖G - 1‖ := by simpa using entry_le (G - 1) 0 1
  refine hdet.trans ?_
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  change _ ≤ (2*Λ+1)*‖G - 1‖
  exact (add_le_add (add_le_add (mul_le_mul (hd 0) (metric_entry ho 1 1)
    (abs_nonneg _) (norm_nonneg _)) (hd 1)) (mul_le_mul hc (metric_entry ho 1 0)
      (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end Curvature.Optical.ParallelFrame
