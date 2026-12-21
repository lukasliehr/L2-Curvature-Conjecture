import Curvature.Einstein.State.Path
import Curvature.Einstein.State.Graph
import Curvature.Einstein.TameProduct

/-!
# Products of state derivatives in the commuted equation

For `st:fd029-1:normalized-energy`, keep a pointwise upper bound
uniform over the entire family of slices. Its monomials remember the
total derivative order, how many factors involve Y, and lower and upper
bounds on the number of factors. A product concatenates the two finite
index types, with no restriction on repeated slots or derivative orders.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Commutator
open Sobolev (axis MultiIndex)
open Weighted (degree)
open Reduction (E State)

structure Slice (L : Region) where
  G : Domain → E
  V : Domain → State
  Y : Domain → State
  values : ∀ x, G x ∈ Reduction.region L
  smoothG : ContDiff ℝ ∞ G
  smoothV : ContDiff ℝ ∞ V
  smoothY : ContDiff ℝ ∞ Y
  gradient : ∀ x j, fderiv ℝ G x (axis j) = Reduction.row j.succ (V x)

variable {L : Region}

def Slice.field (Z : Slice L) (i : Fin 2) : Domain → State := ![Z.V,Z.Y] i

theorem Slice.smooth (Z : Slice L) (i : Fin 2) : ContDiff ℝ ∞ (Z.field i) := by
  fin_cases i
  · exact Z.smoothV
  · exact Z.smoothY

def monomial {ι : Type} [Fintype ι] (β : ι → MultiIndex 3) (σ : ι → Fin 2)
    (Z : Slice L) (x : Domain) : ℝ :=
  ∏ i, Tame.factor (β i) (Z.field (σ i)) x

/-- The four bounds are total order, number of Y factors, minimum length
and maximum length, in that order. Coefficients and derivative lists are
chosen independently of the slice. -/
inductive Envelope (L : Region) (d y n m : ℕ) : (Slice L → Domain → ℝ) → Prop
  | zero : Envelope L d y n m 0
  | term {ι : Type} [Fintype ι] (β : ι → MultiIndex 3) (σ : ι → Fin 2) (C : ℝ)
      (hC : 0 ≤ C) (hd : ∑ i, degree (β i) ≤ d)
      (hy : ∑ i, (if σ i = 1 then 1 else 0 : ℕ) ≤ y)
      (hn : n ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m) :
      Envelope L d y n m (fun Z x => C * monomial β σ Z x)
  | add {f g} (hf : Envelope L d y n m f) (hg : Envelope L d y n m g) :
      Envelope L d y n m (f + g)

namespace Envelope
variable {d y n m d' y' n' m' : ℕ} {f g : Slice L → Domain → ℝ}

theorem nonneg (hf : Envelope L d y n m f) (Z : Slice L) (x : Domain) : 0 ≤ f Z x := by
  induction hf with
  | zero => exact le_rfl
  | term β σ C hC _ _ _ _ =>
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂

theorem continuous (hf : Envelope L d y n m f) (Z : Slice L) : Continuous (f Z) := by
  induction hf with
  | zero => exact continuous_const
  | term β σ C _ _ _ _ _ =>
    exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
      Tame.factor_continuous (Z.smooth (σ i)) (β i))
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem mono (hf : Envelope L d y n m f) (hd : d ≤ d') (hy : y ≤ y')
    (hn : n' ≤ n) (hm : m ≤ m') : Envelope L d' y' n' m' f := by
  induction hf with
  | zero => exact .zero
  | term β σ C hC h₁ h₂ h₃ h₄ =>
    exact .term β σ C hC (h₁.trans hd) (h₂.trans hy) (hn.trans h₃) (h₄.trans hm)
  | add _ _ h₁ h₂ => exact .add h₁ h₂

theorem scale (hf : Envelope L d y n m f) {C : ℝ} (hc : 0 ≤ C) :
    Envelope L d y n m (fun Z x => C * f Z x) := by
  induction hf with
  | zero => simp only [Pi.zero_apply,mul_zero]; exact .zero
  | term β σ B hB h₁ h₂ h₃ h₄ =>
    simp only [← mul_assoc]
    exact .term β σ (C*B) (mul_nonneg hc hB) h₁ h₂ h₃ h₄
  | add _ _ h₁ h₂ =>
    simp only [Pi.add_apply,mul_add]
    exact .add h₁ h₂

private theorem product_term {ι κ : Type} [Fintype ι] [Fintype κ]
    (β : ι → MultiIndex 3) (σ : ι → Fin 2) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∑ i, degree (β i) ≤ d) (hy : ∑ i, (if σ i = 1 then 1 else 0 : ℕ) ≤ y)
    (hn : n ≤ Fintype.card ι) (hm : Fintype.card ι ≤ m)
    (γ : κ → MultiIndex 3) (τ : κ → Fin 2) (B : ℝ) (hB : 0 ≤ B)
    (hd' : ∑ i, degree (γ i) ≤ d') (hy' : ∑ i, (if τ i = 1 then 1 else 0 : ℕ) ≤ y')
    (hn' : n' ≤ Fintype.card κ) (hm' : Fintype.card κ ≤ m') :
    Envelope L (d+d') (y+y') (n+n') (m+m')
      ((fun Z x => C * monomial β σ Z x) * fun Z x => B * monomial γ τ Z x) := by
  have he : ((fun (Z : Slice L) x => C * monomial β σ Z x) * fun Z x => B * monomial γ τ Z x) =
      fun Z x => C*B * monomial (Sum.elim β γ) (Sum.elim σ τ) Z x := by
    funext Z x
    simp only [Pi.mul_apply,monomial,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
    ring
  rw [he]
  refine .term _ _ _ (mul_nonneg hC hB) ?_ ?_ ?_ ?_
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add hd hd'
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using! add_le_add hy hy'
  · rw [Fintype.card_sum]; exact add_le_add hn hn'
  · rw [Fintype.card_sum]; exact add_le_add hm hm'

theorem mul (hf : Envelope L d y n m f) (hg : Envelope L d' y' n' m' g) :
    Envelope L (d+d') (y+y') (n+n') (m+m') (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h₁ h₂ => rw [add_mul]; exact .add h₁ h₂
  | term β σ C hC hd hy hn hm =>
    induction hg with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h₁ h₂ => rw [mul_add]; exact .add h₁ h₂
    | term γ τ B hB hd' hy' hn' hm' =>
      exact product_term β σ C hC hd hy hn hm γ τ B hB hd' hy' hn' hm'

end Envelope
end Curvature.Einstein.Iteration.Commutator
