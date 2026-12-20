import Curvature.Elliptic.GradientEstimates.Regular

/-!
# Exact coefficient maxima and the integer-order norm

In `st:elliptic:potential-window:gradient` take the maximum of the
essential operator norms over the positive orders only. An empty set
of indices gives zero, and this value is never used in the recurrence.
-/

open Filter MeasureTheory Set Finset
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.GradientEstimates
open Sobolev Mixed QuotientEnergy
open Weighted (degree degree_step)

variable {j m : ℕ} {a b : ℝ} {q : Field Mat}

def opSize (q : Field Mat) (β : MultiIndex 3) : ℝ≥0∞ :=
  eLpNorm (fun x => euclideanOperator (derivs axis β q x)) ⊤ volume

def maxOp (q : Field Mat) (j : ℕ) : ℝ :=
  (((indices 3 j).erase 0).sup (opSize q)).toReal

theorem maxOp_nonneg (q : Field Mat) (j : ℕ) : 0 ≤ maxOp q j := ENNReal.toReal_nonneg

structure Coefficients (q : Field Mat) (a b : ℝ) (m : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ q
  symm : ∀ x, (q x).IsSymm
  lower : 0 < a
  order : a ≤ b
  bounds : ∀ x (v : Point), a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (q x) v,v⟫ ∧
    ⟪euclideanOperator (q x) v,v⟫ ≤ b * ‖v‖ ^ 2
  derivatives : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ m+1 →
    MemLp (derivs axis β q) ⊤ volume

theorem Coefficients.finite (h : Coefficients q a b m) (hj : j ≤ m+1) :
    ((indices 3 j).erase 0).sup (opSize q) < ⊤ := by
  apply (Finset.sup_lt_iff (by simp)).mpr
  intro β hβ
  obtain ⟨hne,hb⟩ := mem_erase.mp hβ
  exact (eLpNorm_mono fun x => opNorm_le_frobenius (derivs axis β q x)).trans_lt
    (h.derivatives β hne ((Weighted.mem_indices.mp hb).trans hj)).2

theorem Coefficients.bounded (h : Coefficients q a b m) (hj : j ≤ m+1)
    (β : MultiIndex 3) (hne : β ≠ 0) (hβ : degree β ≤ j) :
    ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ maxOp q j := by
  have he := Finset.le_sup (f := opSize q) (mem_erase.mpr ⟨hne,Weighted.mem_indices.mpr hβ⟩)
  filter_upwards [ae_le_eLpNormEssSup (μ := volume)
    (f := fun x => euclideanOperator (derivs axis β q x))] with x hx
  have h₁ : ‖euclideanOperator (derivs axis β q x)‖ₑ ≤ opSize q β := by
    rwa [opSize,eLpNorm_exponent_top]
  simpa only [toReal_enorm,maxOp] using! ENNReal.toReal_mono (h.finite hj).ne (h₁.trans he)

theorem Coefficients.ellipticity (h : Coefficients q a b m) (hj : j ≤ m) :
    Ellipticity q a b (maxOp q (j+1)) := by
  refine ⟨h.smooth,h.symm,h.lower,h.order,maxOp_nonneg _ _,h.bounds,fun i => ?_⟩
  have h₁ : degree (unitIndex i) = 1 := by simp
  have h₂ : unitIndex i ≠ 0 := by intro hh; rw [hh,Weighted.degree_zero] at h₁; omega
  have he := h.bounded (Nat.succ_le_succ hj) _ h₂ (by omega)
  have heq : derivs axis (unitIndex i) q = DifferenceQuotient.coord i q := by
    funext x
    have hh := derivs_step axis h.smooth.contDiffOn isOpen_univ 0 i (mem_univ x)
    simpa only [zero_add,derivs_zero,DifferenceQuotient.coord] using! hh
  rwa [heq] at he

def sobolevSize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : L2Field E) (j : ℕ) : ℝ := total (fun γ => n₂ (jet f γ)) j

theorem size_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : L2Field E) (j : ℕ) : 0 ≤ sobolevSize f j := sum_nonneg fun _ _ => n₂_nonneg _

theorem jet_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : L2Field E) {γ : MultiIndex 3} (hγ : degree γ ≤ j) :
    n₂ (jet f γ) ≤ sobolevSize f j :=
  single_le_sum (f := fun α => n₂ (jet f α)) (fun _ _ => n₂_nonneg _) (Weighted.mem_indices.mpr hγ)

end Curvature.Elliptic.GradientEstimates
