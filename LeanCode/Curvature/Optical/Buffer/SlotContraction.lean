import Curvature.TransportCap.Cap
import Mathlib.Algebra.Order.Chebyshev

/-!
# Contraction of two slots of a tensor power

For Definition `st:fd115-2:fixed-estimates`. The contraction of the first two slots of an array of
components over a three-dimensional space has norm at most `√3`. It sends the components of
`U w^{⊗(k+2)}` to the ones of `U|w|² w^{⊗k}`.
-/

open Finset
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space)
open TransportCap (power power_apply)

/-- The slot indices `(i,i,I)`. -/
def pairIndex (k : ℕ) (z : Fin 3 × (Fin k → Fin 3)) : Fin (k+2) → Fin 3 :=
  Fin.cons z.1 (Fin.cons z.1 z.2 : Fin (k+1) → Fin 3)

theorem pairIndex_injective (k : ℕ) : Function.Injective (pairIndex k) := fun z z' h => by
  obtain ⟨h1,h2⟩ := Fin.cons_injective2 h
  exact Prod.ext h1 (Fin.cons_injective2 h2).2

/-- The contraction of the first two slots, as a linear map. -/
def contractSlots (k : ℕ) : (PiLp 2 fun _ : Fin (k+2) → Fin 3 => ℂ) →ₗ[ℂ]
    PiLp 2 fun _ : Fin k → Fin 3 => ℂ where
  toFun X := WithLp.toLp 2 fun I => ∑ i, X (pairIndex k (i,I))
  map_add' X Y := by
    refine PiLp.ext fun I => ?_
    simp only [PiLp.add_apply,sum_add_distrib]
  map_smul' c X := by
    refine PiLp.ext fun I => ?_
    simp only [PiLp.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]

theorem contractSlots_apply (k : ℕ) (X : PiLp 2 fun _ : Fin (k+2) → Fin 3 => ℂ)
    (I : Fin k → Fin 3) : contractSlots k X I = ∑ i, X (pairIndex k (i,I)) := rfl

theorem contractSlots_norm (k : ℕ) (X : PiLp 2 fun _ : Fin (k+2) → Fin 3 => ℂ) :
    ‖contractSlots k X‖ ≤ √3 * ‖X‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  have h1 (I : Fin k → Fin 3) : ‖contractSlots k X I‖ ^ 2 ≤
      3 * ∑ i, ‖X (pairIndex k (i,I))‖ ^ 2 := by
    rw [contractSlots_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖X (pairIndex k (i,I))‖)
  refine (sum_le_sum fun I _ => h1 I).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm,← Fintype.sum_prod_type' fun i I => ‖X (pairIndex k (i,I))‖ ^ 2]
  rw [← sum_image (f := fun J => ‖X J‖ ^ 2) (s := univ) (g := pairIndex k)
    fun _ _ _ _ h => pairIndex_injective k h]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- The contraction of the first two slots. -/
def contractPair (k : ℕ) : (PiLp 2 fun _ : Fin (k+2) → Fin 3 => ℂ) →L[ℂ]
    PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  (contractSlots k).mkContinuous √3 (contractSlots_norm k)

theorem contractPair_norm (k : ℕ) (X : PiLp 2 fun _ : Fin (k+2) → Fin 3 => ℂ) :
    ‖contractPair k X‖ ≤ √3 * ‖X‖ := contractSlots_norm k X

/-- The contraction of `U w^{⊗(k+2)}` is `U|w|² w^{⊗k}`. -/
theorem contractPair_power (k : ℕ) (w : Space) (z : ℂ) :
    contractPair k (power (k+2) w z) = power k w (((‖w‖^2 : ℝ) : ℂ) * z) := by
  refine PiLp.ext fun I => ?_
  change ∑ i, power (k+2) w z (pairIndex k (i,I)) = _
  have h1 (i : Fin 3) : ∏ m, w (pairIndex k (i,I) m) = w i ^ 2 * ∏ m, w (I m) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [pairIndex,Fin.cons_zero,Fin.cons_succ]
    ring
  simp only [power_apply,h1,smul_eq_mul,Complex.ofReal_mul]
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  ring

end Curvature.Optical.Buffer
