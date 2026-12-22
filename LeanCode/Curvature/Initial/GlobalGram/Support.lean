import Curvature.Initial.GlobalGram.Windows

/-!
# Where the Gram tests are used

For `st:scalar-assembly:global-Gram-thm`, the diagonal and its
immediate neighbours lie in a single tested ball or band. For
all other short pairs use a single lower-frequency input equal
to the sum over the allowed window.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open Angular (Space)
open FIO (Scalar)
open ScalarAssembly (shell BallSupport band)
open Bounds (D)

def Tested (f : D) : Prop := BallSupport f 2 ∨ ∃ Λ : ℝ, 1 ≤ Λ ∧ f ∈ band Λ 2

def Upper (v : D) (Λ : ℝ) : Prop :=
  ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → v.val ξ = 0

def group (I : Finset ℕ) (J j : ℕ) := window I 2 (6*J) j

theorem single_support (f : Scalar) (j : ℕ) :
    ∀ᵐ ξ ∂volume, ξ ∉ shell j → (piece f j).val ξ = 0 :=
  (piece_ae f j).mono fun _ he hξ => he.trans (indicator_of_notMem hξ _)

theorem tested_of_support (v : D) (k : ℕ)
    (h : ∀ᵐ ξ ∂volume, ξ ∉ shell k → ξ ∉ shell (k+1) → v.val ξ = 0) : Tested v := by
  cases k with
  | zero =>
    left
    filter_upwards [h] with ξ hξ ht
    exact hξ (fun h => by have := shell_upper h; norm_num at this; linarith)
      fun h => by have := shell_upper h; norm_num at this; linarith
  | succ k =>
    refine Or.inr ⟨2^(k+1),one_le_pow₀ (by norm_num),?_⟩
    filter_upwards [h] with ξ hξ ht
    have hu : 2 * (2:ℝ)^(k+1) = 2^(k+1+1) := by rw [pow_succ _ (k+1),mul_comm]
    have hl : (2:ℝ)^(k+1) / 2 = 2^k := by rw [pow_succ]; ring
    rw [hl,hu] at ht
    exact hξ (fun hz => ht ⟨shell_lower hz (by omega),(shell_upper hz).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))⟩)
      fun hz => ht ⟨shell_lower hz (by omega),(shell_upper hz).le⟩

theorem piece_tested (f : Scalar) (j : ℕ) : Tested (piece f j) :=
  tested_of_support _ j ((single_support f j).mono fun _ he hn _ => he hn)

theorem adjacent_tested (f : Scalar) (k : ℕ) :
    Tested (piece f k + piece f (k+1)) ∧ Tested (piece f k - piece f (k+1)) := by
  constructor
  · apply tested_of_support _ k
    filter_upwards [single_support f k,single_support f (k+1),
      Lp.coeFn_add (piece f k).val (piece f (k+1)).val] with ξ hk hj he h₁ h₂
    exact he.trans (by rw [Pi.add_apply,hk h₁,hj h₂,zero_add])
  · apply tested_of_support _ k
    filter_upwards [single_support f k,single_support f (k+1),
      Lp.coeFn_sub (piece f k).val (piece f (k+1)).val] with ξ hk hj he h₁ h₂
    exact he.trans (by rw [Pi.sub_apply,hk h₁,hj h₂,sub_zero])

theorem upper_piece (f : Scalar) (j : ℕ) : Upper (piece f (j+1)) (2^j) := by
  filter_upwards [single_support f (j+1)] with ξ hh hξ
  exact hh fun h => hξ ⟨shell_lower h (by omega),
    (shell_upper h).le.trans_eq (by rw [pow_succ,mul_comm])⟩

theorem lower_group (f : Scalar) (I : Finset ℕ) (J j : ℕ) :
    BallSupport (part f (group I J (j+1))) (2^j/2) := by
  filter_upwards [part_ae f (group I J (j+1))] with ξ he hξ
  refine he.trans (indicator_of_notMem (fun h => ?_) _)
  obtain ⟨k,hk,h⟩ := mem_union.mp h
  have ha := (mem_window.mp hk).2.1
  refine hξ.not_ge ((shell_upper h).le.trans ?_)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Curvature.Initial.GlobalGram
