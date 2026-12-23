import Curvature.Optical.AngularGeometry.FrameBounds

/-!
# Endomorphisms acting in one slot

For the norm bounds in `st:a19-massive-shear:commutators`. An array `E_{acj}` acts on slot `i` of a
tensor by `T_{ax} = ∑_c E_{acx_i} F_{x_1…c…x_r}`. By the Cauchy–Schwarz inequality in `c` the
square-sum norm of `T` is at most the product of the norms of `E` and `F`.
-/

open Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Function (update)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type*} [Fintype κ] {r : ℕ}

/-- The square-sum norm of an array with three indices. -/
def arrayLength (S : κ → κ → κ → ℝ) : ℝ := √(∑ a, ∑ c, ∑ j, S a c j ^ 2)

theorem arrayLength_nonneg (S : κ → κ → κ → ℝ) : 0 ≤ arrayLength S := Real.sqrt_nonneg _

theorem arrayLength_sq (S : κ → κ → κ → ℝ) : arrayLength S ^ 2 = ∑ a, ∑ c, ∑ j, S a c j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

private theorem arrayLength_eq (S : κ → κ → κ → ℝ) : arrayLength S =
    ‖(WithLp.toLp 2 fun x : κ × κ × κ => S x.1 x.2.1 x.2.2 : EuclideanSpace ℝ (κ × κ × κ))‖ := by
  rw [arrayLength,EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp

theorem arrayLength_add (S S' : κ → κ → κ → ℝ) :
    arrayLength (fun a c j => S a c j + S' a c j) ≤ arrayLength S + arrayLength S' := by
  rw [arrayLength_eq,arrayLength_eq,arrayLength_eq]
  exact norm_add_le (WithLp.toLp 2 fun x : κ × κ × κ => S x.1 x.2.1 x.2.2 :
    EuclideanSpace ℝ (κ × κ × κ)) (WithLp.toLp 2 fun x => S' x.1 x.2.1 x.2.2)

theorem arrayLength_neg (S : κ → κ → κ → ℝ) :
    arrayLength (fun a c j => -S a c j) = arrayLength S := by
  simp only [arrayLength,neg_sq]

theorem arrayLength_mono {S S' : κ → κ → κ → ℝ} (h : ∀ a c j, |S a c j| ≤ S' a c j) :
    arrayLength S ≤ arrayLength S' :=
  Real.sqrt_le_sqrt (sum_le_sum fun a _ => sum_le_sum fun c _ => sum_le_sum fun j _ =>
    sq_le_sq' (by linarith [neg_abs_le (S a c j),h a c j]) ((le_abs_self _).trans (h a c j)))

/-- A product array. -/
theorem arrayLength_mul (x : κ → κ → ℝ) (y : κ → ℝ) :
    arrayLength (fun a c j => x a j * y c) = √(∑ a, ∑ j, x a j ^ 2) * √(∑ c, y c ^ 2) := by
  rw [arrayLength,← Real.sqrt_mul (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ => mul_pow _ _ _

theorem arrayLength_mul' (x : κ → κ → ℝ) (y : κ → ℝ) :
    arrayLength (fun a c j => x a c * y j) = √(∑ a, ∑ c, x a c ^ 2) * √(∑ j, y j ^ 2) := by
  rw [arrayLength,← Real.sqrt_mul (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_pow _ _ _

/-! ### Arrays with a front index -/

/-- The square-sum norm of an array with a front index and `r` further indices. -/
def pairLength (φ : κ → (Fin r → κ) → ℝ) : ℝ := √(∑ a, ∑ x, φ a x ^ 2)

theorem pairLength_nonneg (φ : κ → (Fin r → κ) → ℝ) : 0 ≤ pairLength φ := Real.sqrt_nonneg _

theorem pairLength_sq (φ : κ → (Fin r → κ) → ℝ) : pairLength φ ^ 2 = ∑ a, ∑ x, φ a x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

private theorem pairLength_eq (φ : κ → (Fin r → κ) → ℝ) : pairLength φ =
    ‖(WithLp.toLp 2 fun x : κ × (Fin r → κ) => φ x.1 x.2 :
      EuclideanSpace ℝ (κ × (Fin r → κ)))‖ := by
  rw [pairLength,EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  simp

theorem pairLength_add (φ φ' : κ → (Fin r → κ) → ℝ) :
    pairLength (fun a x => φ a x + φ' a x) ≤ pairLength φ + pairLength φ' := by
  rw [pairLength_eq,pairLength_eq,pairLength_eq]
  exact norm_add_le (WithLp.toLp 2 fun x : κ × (Fin r → κ) => φ x.1 x.2 :
    EuclideanSpace ℝ (κ × (Fin r → κ))) (WithLp.toLp 2 fun x => φ' x.1 x.2)

theorem pairLength_neg (φ : κ → (Fin r → κ) → ℝ) :
    pairLength (fun a x => -φ a x) = pairLength φ := by simp only [pairLength,neg_sq]

theorem pairLength_sum {ι : Type*} (I : Finset ι) (φ : ι → κ → (Fin r → κ) → ℝ) :
    pairLength (fun a x => ∑ i ∈ I, φ i a x) ≤ ∑ i ∈ I, pairLength (φ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [pairLength]
  | insert i I hi ih =>
    simp only [sum_insert hi]
    exact (pairLength_add (φ i) fun a x => ∑ i ∈ I, φ i a x).trans (by gcongr)

variable (e : κ → V)

theorem frameLength_cons (T : V [×(r+1)]→L[ℝ] ℝ) : frameLength e T =
    pairLength (fun a x => T (Fin.cons (e a) (e ∘ x) : Fin (r+1) → V)) := by
  have h₀ (a : κ) (x : Fin r → κ) :
      ((0 : Fin (r+1)).insertNth (e a) (e ∘ x) : Fin (r+1) → V) = Fin.cons (e a) (e ∘ x) :=
    Fin.insertNth_zero' _ _
  refine (pow_left_inj₀ (frameLength_nonneg e T) (pairLength_nonneg _) two_ne_zero).mp ?_
  rw [frameLength_slot e 0,pairLength_sq,sum_comm]
  simp only [h₀]

/-- A matrix acting on the front slot. -/
theorem front_le (S : κ → κ → ℝ) (F : V [×(r+1)]→L[ℝ] ℝ) :
    pairLength (fun a x => ∑ c, S a c * F (Fin.cons (e c) (e ∘ x) : Fin (r+1) → V)) ≤
      √(∑ a, ∑ c, S a c ^ 2) * frameLength e F := by
  refine (pow_le_pow_iff_left₀ (pairLength_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (frameLength_nonneg e _)) two_ne_zero).mp ?_
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    frameLength_cons,pairLength_sq,pairLength_sq,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (f := fun c (x : Fin r → κ) =>
    F (Fin.cons (e c) (e ∘ x) : Fin (r+1) → V) ^ 2),mul_sum]
  exact sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq _ _ _

/-- The action of an array in one slot of a tensor. -/
theorem slot_le (S : κ → κ → κ → ℝ) (i : Fin r) (F : V [×r]→L[ℝ] ℝ) :
    pairLength (fun a (x : Fin r → κ) => ∑ c, S a c (x i) * F (e ∘ update x i c)) ≤
      arrayLength S * frameLength e F := by
  obtain _ | r := r
  · exact i.elim0
  refine (pow_le_pow_iff_left₀ (pairLength_nonneg _)
    (mul_nonneg (arrayLength_nonneg _) (frameLength_nonneg e _)) two_ne_zero).mp ?_
  have h₁ (a : κ) (j : κ) (y : Fin r → κ) :
      (∑ c, S a c ((i.insertNth j y : Fin (r+1) → κ) i) *
        F (e ∘ update (i.insertNth j y : Fin (r+1) → κ) i c)) ^ 2 ≤
        (∑ c, S a c j ^ 2) * ∑ c, F (e ∘ (i.insertNth c y : Fin (r+1) → κ)) ^ 2 := by
    have hu (c : κ) : update (i.insertNth j y : Fin (r+1) → κ) i c = i.insertNth c y := by
      simp
    simp only [hu,Fin.insertNth_apply_same]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [mul_pow,arrayLength_sq,frameLength_sq,pairLength_sq]
  calc _ = ∑ a, ∑ y : Fin r → κ, ∑ j, (∑ c, S a c ((i.insertNth j y : Fin (r+1) → κ) i) *
        F (e ∘ update (i.insertNth j y : Fin (r+1) → κ) i c)) ^ 2 :=
        sum_congr rfl fun a _ => sum_slot i _
    _ ≤ ∑ a, ∑ y : Fin r → κ, ∑ j,
        (∑ c, S a c j ^ 2) * ∑ c, F (e ∘ (i.insertNth c y : Fin (r+1) → κ)) ^ 2 :=
        sum_le_sum fun a _ => sum_le_sum fun y _ => sum_le_sum fun j _ => h₁ a j y
    _ = (∑ a, ∑ c, ∑ j, S a c j ^ 2) *
        ∑ y : Fin r → κ, ∑ c, F (e ∘ (i.insertNth c y : Fin (r+1) → κ)) ^ 2 := by
        rw [sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul,sum_comm]
    _ = _ := by rw [← sum_slot i fun x => F (e ∘ x) ^ 2]

end Curvature.Optical.MassiveShear
