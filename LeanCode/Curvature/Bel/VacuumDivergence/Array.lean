import Curvature.Bel.Q.Frame
import Mathlib.Tactic.LinearCombination

/-!
# Differential Bianchi cancellation on arrays

Theorem 19.17 (`sc:bel:vacuum-divergence`). All four original slots
are retained in every derivative. The first equation is the vanishing
divergence, and the cyclic equation uses the derivative index.
-/

noncomputable section

namespace Curvature.Bel.VacuumDivergence

open WeylArray

structure Bianchi (D : Slot → Components) : Prop where
  contracted : ∀ i c j, ∑ a, sign a * D a a i c j = 0
  cyclic : ∀ a b i d j, D a b i d j + D b i a d j + D i a b d j = 0
  skew : ∀ a b i d j, D a b i d j = -D a i b d j

def tr (P : Components) (c d : Slot) := ∑ a, sign a * P a a c d

def correctedFrame (P : Components) : Components :=
  fun a b c d => P a b c d + P a b d c - 1/2 * lorentz a b * tr P c d

variable {F : Components} {D : Slot → Components}

theorem first_term (h : Bianchi D) (F : Components) (b c d : Slot) :
    ∑ a, sign a * part (D a) F a b c d = 0 := by
  simp only [part,Finset.mul_sum]
  rw [← Finset.sum_comm_cycle]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = sign i * sign j * F b i d j * ∑ a, sign a * D a a i c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h.contracted,mul_zero]

theorem second_term (h : Bianchi D) (hf : PairSkew F) (b c d : Slot) :
    ∑ a, sign a * part F (D a) a b c d = 1/2 * tr (part F (D b)) c d := by
  let f (a i j : Slot) := sign a * sign i * sign j * D a b i d j * F a i c j
  have he (a i j : Slot) :
      f a i j + f i a j = sign a * sign i * sign j * D b a i d j * F a i c j := by
    unfold f
    rw [hf.first i a c j,h.skew i b a d j,neg_eq_of_add_eq_zero_left (h.cyclic a b i d j),
      h.skew b i a d j]
    ring
  have hh : (∑ a, ∑ i, ∑ j, (f a i j + f i a j)) = 2 * ∑ a, ∑ i, ∑ j, f a i j := by
    simp only [Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [two_mul]
  simp only [he] at hh
  have hv : (∑ a, sign a * part F (D a) a b c d) = ∑ a, ∑ i, ∑ j, f a i j := by
    simp only [part,Finset.mul_sum,f,mul_assoc]
  rw [hv,← mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),← hh]
  rw [← mul_assoc,show (2:ℝ) * (1/2) = 1 by norm_num,one_mul]
  simp only [tr,part,Finset.mul_sum,mul_assoc]

theorem trace_exchange (F G : Components) (c d : Slot) :
    tr (part F G) c d = tr (part G F) d c := by
  simp only [tr,part,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem trace_term (P : Slot → Components) (b c d : Slot) :
    ∑ a, sign a * (1/2 * lorentz a b * tr (P a) c d) = 1/2 * tr (P b) c d := by
  simp [lorentz,Matrix.diagonal_apply,mul_ite,ite_mul]
  linear_combination 1/2 * tr (P b) c d * sign_sq b

theorem cancellation (h : Bianchi D) (hf : PairSkew F) (b c d : Slot) :
    ∑ a, sign a * (correctedFrame (part (D a) F) a b c d +
      correctedFrame (part F (D a)) a b c d) = 0 := by
  simp only [correctedFrame,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [first_term h,first_term h,second_term h hf,second_term h hf,
    trace_term (fun a => part (D a) F),trace_term (fun a => part F (D a)),trace_exchange (D b)]
  ring

end Curvature.Bel.VacuumDivergence
