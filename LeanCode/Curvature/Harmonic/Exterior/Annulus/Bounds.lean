import Curvature.Harmonic.Exterior.Annulus.Jet

/-!
# Splitting the ordered Sobolev norm at the outer radius

Integrate the squared classical arrays on the exterior tail and
estimate them by their pointwise suprema on the compact annulus.
This keeps the annular dependence linear, including equal radii.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (Region vol exterior StringIndex directions)
open Sobolev (directional axis)
open Sobolev.Morrey (supSize)
open Extension.Ball.Density (D₁)
open LimitNotation (classicalArray cSize)
open Calculus.ProductDerivative (Field)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {x : X} {R T D : ℝ} {q j : ℕ}

def factor (q : ℕ) (R T : ℝ) : ℝ≥0∞ :=
  ((q+1 : ℝ≥0∞) * volume (annulus R T)) ^ (1/2:ℝ)

theorem factor_finite (q : ℕ) (R T : ℝ) : factor q R T < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (by finiteness) (annulus_compact R T).measure_ne_top)

theorem factor_sq (q : ℕ) (R T : ℝ) :
    factor q R T ^ 2 = (q+1 : ℝ≥0∞) * volume (annulus R T) := by
  rw [factor,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

private theorem split_square {A : Type*} [NormedAddCommGroup A] (u : X → A) {L : ℝ≥0∞}
    (hu : ∀ x ∈ annulus R T, ‖u x‖ₑ ≤ L) :
    eLpNorm u 2 (vol (exterior R)) ^ 2 ≤ eLpNorm u 2 (vol (exterior T)) ^ 2 +
      L ^ 2 * volume (annulus R T) := by
  have hh : (exterior R : Set X) ⊆ (exterior T : Set X) ∪ annulus R T := by
    intro x hx
    by_cases h : T < ‖x‖
    · exact .inl h
    · exact .inr ⟨le_of_lt (show R < ‖x‖ from hx),le_of_not_gt h⟩
  rw [Weighted.eLpNorm_two_sq,Weighted.eLpNorm_two_sq]
  refine (lintegral_mono_set hh).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_))
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem (annulus_compact R T).measurableSet).mono fun x hx =>
    pow_le_pow_left₀ zero_le (hu x hx) _)

variable [CompleteSpace E]

theorem annulus_estimate {L : ℝ≥0∞} (hT : R ≤ T)
    (hs : ContDiffOn ℝ ∞ f (exterior R))
    (hu : ∀ j ≤ q, ∀ x ∈ annulus R T, ‖classicalArray j f x‖ₑ ≤ L) :
    hnorm (exterior R) q f ≤ hnorm (exterior T) q f + factor q R T * L := by
  have ht : (exterior T : Set X) ⊆ exterior R := fun _ hx => lt_of_le_of_lt hT hx
  apply Weighted.le_of_sq_eNorm
  rw [hnorm_classical_sq hs,add_sq,hnorm_classical_sq (hs.mono ht : ContDiffOn ℝ ∞ f (exterior T)),
    mul_pow,factor_sq]
  have H := Finset.sum_le_sum (s := Finset.univ) fun j : Fin (q+1) => fun _ =>
    split_square (classicalArray j.val f) (hu _ (Nat.le_of_lt_succ j.isLt))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at H
  refine H.trans (add_le_add (le_add_right le_rfl) ?_)
  exact le_of_eq (by ring)

theorem annulus_sum (hT : R ≤ T) (hu : {x : X | R ≤ ‖x‖} ⊆ Ω)
    (hs : ContDiffOn ℝ ∞ f Ω) (q : ℕ) :
    hnorm (exterior R) q f ≤ hnorm (exterior T) q f + factor q R T * cSize (annulus R T) q f := by
  have hsub : (exterior R : Set X) ⊆ Ω := fun _ hx => hu (le_of_lt (show R < ‖_‖ from hx))
  exact annulus_estimate hT (hs.mono hsub) fun _ hj _ hx => array_bound hx hj

theorem annulus_first (hT : R ≤ T) (hu : {x : X | R ≤ ‖x‖} ⊆ Ω)
    (hs : ContDiffOn ℝ ∞ f Ω) (q : ℕ) :
    hnorm (exterior R) q (D₁ f) ≤ hnorm (exterior T) q (D₁ f) +
      factor q R T * cSize (annulus R T) (q+1) f := by
  have hsub : (exterior R : Set X) ⊆ Ω := fun _ hx => hu (le_of_lt (show R < ‖_‖ from hx))
  refine annulus_estimate hT ((first_smooth hs).mono hsub) ?_
  intro j hj x hx
  rw [← ofReal_norm,classical_first hs (hu hx.1) j,ofReal_norm]
  exact array_bound hx (Nat.succ_le_succ hj)

end Curvature.Harmonic.ExteriorChart
