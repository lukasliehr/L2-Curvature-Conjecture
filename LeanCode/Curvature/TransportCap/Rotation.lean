import Curvature.TransportCap.Cap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Changes of frame on arrays

For the frame changes in Definition `st:fm139-1:cap-data`. A real matrix with orthonormal columns
acts isometrically on arrays with values in a complex Hilbert space. Products over several slots
have orthonormal columns again, so that the powers `w^{⊗k} ⊗ H` in two orthonormal frames are
related by a linear isometry which depends only on the two frames.
-/

open Finset
open scoped ComplexConjugate
noncomputable section

namespace Curvature.TransportCap

variable {α β α' β' W W' : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Fintype α']
    [Fintype β'] [DecidableEq β'] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] {O : α → β → ℝ} {O' : α' → β' → ℝ} {k : ℕ}

/-- The columns of a real matrix are orthonormal. -/
def Columns (O : α → β → ℝ) : Prop := ∀ b c, ∑ a, O a b * O a c = if b = c then 1 else 0

/-- The matrix on `k` slots. -/
def slots (k : ℕ) (O : α → β → ℝ) (i : Fin k → α) (m : Fin k → β) : ℝ := ∏ j, O (i j) (m j)

omit [Fintype β] in
theorem Columns.slots (h : Columns O) (k : ℕ) : Columns (slots k O) := fun m n => by
  have h1 (i : Fin k → α) : TransportCap.slots k O i m * TransportCap.slots k O i n =
      ∏ j, O (i j) (m j) * O (i j) (n j) := (prod_mul_distrib).symm
  rw [sum_congr rfl fun i _ => h1 i,← Fintype.prod_sum fun j a => O a (m j) * O a (n j)]
  by_cases hm : m = n
  · subst hm
    rw [if_pos rfl]
    exact prod_eq_one fun j _ => (h _ _).trans (if_pos rfl)
  · rw [if_neg hm]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hm
    exact prod_eq_zero (mem_univ j) ((h _ _).trans (if_neg hj))

omit [Fintype β] [Fintype β'] in
theorem Columns.prod (h : Columns O) (h' : Columns O') :
    Columns fun (a : α × α') (b : β × β') => O a.1 b.1 * O' a.2 b.2 := fun b c => by
  have h1 (a : α × α') : O a.1 b.1 * O' a.2 b.2 * (O a.1 c.1 * O' a.2 c.2) =
      O a.1 b.1 * O a.1 c.1 * (O' a.2 b.2 * O' a.2 c.2) := by ring
  rw [sum_congr rfl fun a _ => h1 a]
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_mul_sum (fun a => O a b.1 * O a c.1)
    fun a => O' a b.2 * O' a c.2).symm.trans ?_)
  rw [h,h']
  by_cases h2 : b.1 = c.1 <;> by_cases h3 : b.2 = c.2 <;> simp [h2,h3,Prod.ext_iff]

/-- The action of a real matrix on arrays. -/
def act (O : α → β → ℝ) : PiLp 2 (fun _ : β => W) →ₗ[ℂ] PiLp 2 fun _ : α => W where
  toFun X := WithLp.toLp 2 fun a => ∑ b, ((O a b : ℝ) : ℂ) • X b
  map_add' X Y := by
    ext a
    simp only [PiLp.add_apply,smul_add,sum_add_distrib]
  map_smul' c X := by
    ext a
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun b _ => smul_comm _ _ _

omit [Fintype α] [DecidableEq β] in
theorem act_apply (X : PiLp 2 fun _ : β => W) (a : α) :
    act O X a = ∑ b, ((O a b : ℝ) : ℂ) • X b := rfl

theorem act_norm (h : Columns O) (X : PiLp 2 fun _ : β => W) : ‖act O X‖ = ‖X‖ := by
  have hn (x : W) : (‖x‖ : ℂ) ^ 2 = inner ℂ x x := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  have key : ((∑ a, ‖act O X a‖ ^ 2 : ℝ) : ℂ) = ((∑ b, ‖X b‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc ∑ a, (‖act O X a‖ : ℂ) ^ 2
        = ∑ a, ∑ b, ∑ c, ((O a b * O a c : ℝ) : ℂ) * inner ℂ (X b) (X c) := by
          refine sum_congr rfl fun a _ => ?_
          rw [hn,act_apply,sum_inner]
          refine sum_congr rfl fun b _ => ?_
          rw [inner_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
          push_cast
          ring
      _ = ∑ b, ∑ c, ((∑ a, O a b * O a c : ℝ) : ℂ) * inner ℂ (X b) (X c) := by
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [Complex.ofReal_sum,sum_mul]
      _ = ∑ b, (‖X b‖ : ℂ) ^ 2 := by
          refine sum_congr rfl fun b _ => ?_
          rw [hn,sum_eq_single b (fun c _ hc => by rw [h,if_neg hc.symm]; simp) (by simp),h,
            if_pos rfl,Complex.ofReal_one,one_mul]
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2,Complex.ofReal_injective key]

/-- A matrix with orthonormal columns acts isometrically. -/
def turn (h : Columns O) : PiLp 2 (fun _ : β => W) →ₗᵢ[ℂ] PiLp 2 fun _ : α => W :=
  ⟨act O,act_norm h⟩

theorem turn_apply (h : Columns O) (X : PiLp 2 fun _ : β => W) (a : α) :
    turn h X a = ∑ b, ((O a b : ℝ) : ℂ) • X b := rfl

/-- An isometry of the values acts on arrays. -/
def values (α : Type*) [Fintype α] (T : W →ₗᵢ[ℂ] W') :
    PiLp 2 (fun _ : α => W) →ₗᵢ[ℂ] PiLp 2 fun _ : α => W' where
  toFun X := WithLp.toLp 2 fun a => T (X a)
  map_add' X Y := by
    ext a
    exact map_add T _ _
  map_smul' c X := by
    ext a
    exact map_smul T _ _
  norm_map' X := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (sum_congr rfl fun a _ => congrArg (· ^ 2) (T.norm_map (X a)))

theorem values_apply (T : W →ₗᵢ[ℂ] W') (X : PiLp 2 fun _ : α => W) (a : α) :
    values α T X a = T (X a) := rfl

/-- The powers `w^{⊗k} ⊗ H` in two frames are related by the matrix on `k` slots and by the map of
the values. -/
theorem turn_power {O : Fin 3 → Fin 3 → ℝ} (h : Columns O) (T : W →ₗᵢ[ℂ] W')
    {w w' : Angular.Space} (hw : ∀ a, w' a = ∑ b, O a b * w b) (H : W) :
    turn (h.slots k) (values _ T (power k w H)) = power k w' (T H) := by
  ext i
  have h1 (m : Fin k → Fin 3) : ((slots k O i m : ℝ) : ℂ) • values _ T (power k w H) m =
      ((∏ j, O (i j) (m j) * w (m j) : ℝ) : ℂ) • T H := by
    rw [values_apply,power_apply,map_smul,smul_smul,← Complex.ofReal_mul,slots,prod_mul_distrib]
  rw [turn_apply,sum_congr rfl fun m _ => h1 m,← sum_smul,← Complex.ofReal_sum,
    ← Fintype.prod_sum fun j b => O (i j) b * w b,power_apply]
  simp only [hw]

end Curvature.TransportCap
