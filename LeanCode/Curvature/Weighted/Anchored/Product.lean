import Curvature.Weighted.Anchored.Arrays

/-!
# Multiplication by the perturbation

Pass from the scalar weight −1 product estimate to the central
weight. Cauchy–Schwarz within each row and the Frobenius sum over
rows give the same multiplier constant for the vector-valued map.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored

open RicciCoordinates (Mat)

def P : ℝ := max 1 (productConstant (-1/2) (-1/2)).toReal
def M : ℝ := max 1 (pointConstant (-1/2)).toReal

theorem one_le_P : 1 ≤ P := le_max_left _ _
theorem one_le_M : 1 ≤ M := le_max_left _ _
theorem P_pos : 0 < P := zero_lt_one.trans_le one_le_P
theorem M_pos : 0 < M := zero_lt_one.trans_le one_le_M

theorem sup_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} (hf : MemA f) (hc : Continuous f) (x : X) :
    ‖f x‖ ≤ M * size f := by
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (pointConstant_lt_top (-1/2)).ne hf.2.ne) (hf.pointwise_bound hc x)
  rw [toReal_enorm,powWeight_norm,ENNReal.toReal_mul] at hh
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
    (weight_ge_one x) (show (0:ℝ) ≤ -(-1/2) by norm_num))).trans (hh.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))

theorem scalar_product {f h : X → ℝ} (hf : MemA f) (hh : MemA h) :
    MemA (f*h) ∧ size (f*h) ≤ P * size f * size h := by
  have ht : (-1/2 : ℝ) + -1/2 ≤ -1/2 := by norm_num
  obtain ⟨hu,hb⟩ := hf.two_mul_two hh
  have hd := (weightedNorm_mono_weight ht (f*h) ⊤ 2).trans hb
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (productConstant_lt_top _ _).ne hf.2.ne) hh.2.ne) hd
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at hr
  exact ⟨hu.mono_weight ht,hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg)⟩

theorem repr_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ} {δ : ℝ}
    (f : Fin 3 → Hs ℝ E ⊤ s δ) :
    Hs.repr (∑ i, f i) =ᵐ[vol ⊤] (fun x => ∑ i, Hs.repr (f i) x) := by
  rw [Fin.sum_univ_three]
  filter_upwards [Hs.repr_add (f 0 + f 1) (f 2),Hs.repr_add (f 0) (f 1)] with x he hf
  rw [Fin.sum_univ_three,he,Pi.add_apply,hf,Pi.add_apply]

theorem sum_bound {f : Fin 3 → X → ℝ} (hf : ∀ i, MemA (f i)) :
    MemA (fun x => ∑ i, f i x) ∧ size (fun x => ∑ i, f i x) ≤ ∑ i, size (f i) := by
  let u := fun i => (hf i).toHs ℝ
  have he : Hs.repr (∑ i, u i) =ᵐ[vol ⊤] fun x => ∑ i, f i x := by
    refine (repr_sum u).trans ?_
    filter_upwards [ae_all_iff.mpr fun i => (hf i).repr_toHs ℝ] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  have hs := Hs.mem (∑ i, u i)
  refine ⟨hs.congr he,?_⟩
  rw [← size_congr hs (by rwa [← vol_top] : Hs.repr (∑ i, u i) =ᵐ[volume] fun x => ∑ i, f i x)]
  change (weightedNorm _ _ _ _).toReal ≤ _
  rw [← Hs.norm_eq]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => (hf i).norm_toHs ℝ)

variable {p : X → Mat 3} {u : X → X}

def action (p : X → Mat 3) (u : X → X) (x : X) := euclideanOperator (p x) (u x)

private theorem row (hp : MemA p) (hu : MemA u) (i : Fin 3) :
    MemA (fun x => action p u x i) ∧
    size (fun x => action p u x i) ^ 2 ≤
      (P * size u)^2 * ∑ j, size (fun x => p x i j)^2 := by
  let f := fun j x => p x i j
  let h := fun j x => u x j
  have hb (j) := scalar_product (mat_mem.mp hp i j) (vec_mem.mp hu j)
  obtain ⟨hm,hs⟩ := sum_bound (f := fun j => f j * h j) (fun j => (hb j).1)
  refine ⟨hm,?_⟩
  have ha : size (fun x => action p u x i) ≤ P * ∑ j, size (f j) * size (h j) := by
    rw [Finset.mul_sum]
    exact hs.trans (Finset.sum_le_sum fun j _ => (hb j).2.trans_eq (mul_assoc _ _ _))
  apply (pow_le_pow_left₀ (size_nonneg _) ha 2).trans
  rw [mul_pow,mul_pow,vec_sq hu]
  rw [mul_assoc, mul_comm (∑ j, size (fun x => u x j) ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => size (f j)) (fun j => size (h j)))
    (sq_nonneg _)

theorem product (hp : MemA p) (hu : MemA u) :
    MemA (action p u) ∧ size (action p u) ≤ P * size p * size u := by
  have hm : MemA (action p u) := vec_mem.mpr fun i => (row hp hu i).1
  refine ⟨hm,le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg P_pos.le (size_nonneg _)) (size_nonneg _))⟩
  rw [vec_sq hm,mul_right_comm P,mul_pow,mat_sq hp,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (row hp hu i).2

def multiplyLinear (hp : MemA p) : Column →ₗ[ℝ] Column :=
    { toFun := fun u => (product hp (Hs.mem u)).1.toHs ℝ
      map_add' := by
        intro u v
        apply Hs.ext
        refine ((product hp (Hs.mem (u+v))).1.repr_toHs ℝ).trans ?_
        refine EventuallyEq.trans ?_ (Hs.repr_add _ _).symm
        filter_upwards [Hs.repr_add u v,(product hp (Hs.mem u)).1.repr_toHs ℝ,
          (product hp (Hs.mem v)).1.repr_toHs ℝ] with x he hu hv
        rw [Pi.add_apply,hu,hv,action,he,Pi.add_apply,map_add]
        rfl
      map_smul' := by
        intro c u
        apply Hs.ext
        refine ((product hp (Hs.mem (c • u))).1.repr_toHs ℝ).trans ?_
        refine EventuallyEq.trans ?_ (Hs.repr_smul c _).symm
        filter_upwards [Hs.repr_smul c u,(product hp (Hs.mem u)).1.repr_toHs ℝ] with x he hu
        rw [Pi.smul_apply,hu,action,he,Pi.smul_apply,map_smul]
        rfl }


theorem multiply_le (hp : MemA p) (u : Column) :
    ‖multiplyLinear hp u‖ ≤ P * size p * ‖u‖ := by
  change ‖(product hp (Hs.mem u)).1.toHs ℝ‖ ≤ _
  rw [MemWeighted.norm_toHs,Hs.norm_eq u]
  exact (product hp (Hs.mem u)).2

def multiply (hp : MemA p) : Column →L[ℝ] Column :=
  (multiplyLinear hp).mkContinuous (P * size p) (multiply_le hp)

theorem multiply_ae (hp : MemA p) (u : Column) :
    Hs.repr (multiply hp u) =ᵐ[vol ⊤] action p (Hs.repr u) :=
  (product hp (Hs.mem u)).1.repr_toHs ℝ

theorem multiply_norm (hp : MemA p) : ‖multiply hp‖ ≤ P * size p := by
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg P_pos.le (size_nonneg _)) (multiply_le hp)

end Curvature.Weighted.Anchored
