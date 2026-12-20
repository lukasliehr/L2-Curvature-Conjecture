import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The three-coordinate marginal estimate

Analytic step of `st:fm004-1:coordinate-sobolev`. The time measure is
arbitrary, so the proof treats a full line and a closed interval with
the same argument. The estimate precedes any finiteness assumption.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Curvature.Sobolev.Grid

private theorem root_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : X → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    (∫⁻ x, (A x * B x) ^ (1 / 2 : ℝ) ∂μ) ≤
      ((∫⁻ x, A x ∂μ) * ∫⁻ x, B x ∂μ) ^ (1 / 2 : ℝ) := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hA.pow_const (1 / 2 : ℝ)).aemeasurable (hB.pow_const (1 / 2 : ℝ)).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hh
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hh

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (τ : Measure Z) [SFinite μ] [SFinite ν] [SFinite τ]

omit [SFinite μ] in
theorem triple {A : Y × Z → ℝ≥0∞} {B : X × Z → ℝ≥0∞} {C : X × Y → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    (∫⁻ p, (A p.2 * B (p.1, p.2.2) * C (p.1, p.2.1)) ^ (1 / 2 : ℝ)
      ∂μ.prod (ν.prod τ)) ≤
      ((∫⁻ p, A p ∂ν.prod τ) * (∫⁻ p, B p ∂μ.prod τ) *
        ∫⁻ p, C p ∂μ.prod ν) ^ (1 / 2 : ℝ) := by
  let a := fun y ↦ ∫⁻ z, A (y, z) ∂τ
  let b := fun x ↦ ∫⁻ z, B (x, z) ∂τ
  let D := fun p : X × Y ↦ b p.1 * a p.2
  have ha : Measurable a := hA.lintegral_prod_right'
  have hb : Measurable b := hB.lintegral_prod_right'
  have hd : Measurable D := (hb.comp measurable_fst).mul (ha.comp measurable_snd)
  have he : (∫⁻ p, D p ∂μ.prod ν) =
      (∫⁻ p, A p ∂ν.prod τ) * ∫⁻ p, B p ∂μ.prod τ := by
    rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hB.aemeasurable, mul_comm]
    exact lintegral_prod_mul hb.aemeasurable ha.aemeasurable
  let P := fun p : X × Y × Z ↦
    (A p.2 * B (p.1, p.2.2) * C (p.1, p.2.1)) ^ (1 / 2 : ℝ)
  have hP : Measurable P := by unfold P; fun_prop
  have hP' := hP.comp (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := Z)).measurable
  unfold Function.comp at hP'
  rw [← (measurePreserving_prodAssoc μ ν τ).lintegral_comp hP, lintegral_prod _ hP'.aemeasurable,
    ← he]
  refine le_trans (lintegral_mono ?_) (root_pair (μ.prod ν) hd hC)
  rintro ⟨x, y⟩
  have hA' : Measurable fun z ↦ A (y, z) := by fun_prop
  have hB' : Measurable fun z ↦ B (x, z) := by fun_prop
  let G := fun z ↦ (A (y, z) * B (x, z)) ^ (1 / 2 : ℝ)
  have hG : Measurable G := (hA'.mul hB').pow_const _
  change (∫⁻ z, (A (y,z) * B (x,z) * C (x,y)) ^ (1 / 2 : ℝ) ∂τ) ≤
    (b x * a y * C (x,y)) ^ (1 / 2 : ℝ)
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have he' (z) : (A (y,z) * B (x,z) * C (x,y)) ^ (1 / 2 : ℝ) =
      G z * (C (x,y)) ^ (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ hp
  simp_rw [he']
  rw [lintegral_mul_const _ hG, ENNReal.mul_rpow_of_nonneg _ _ hp, mul_comm (b x) (a y)]
  exact mul_le_mul_left (root_pair τ hA' hB') _

/-- Domination along the three lines through the same point, with an
optional nonnegative trace contribution in the first direction. -/
theorem marginal_bound {v : X × Y × Z → ℝ} {a b c : X × Y × Z → ℝ≥0∞}
    {p : Y × Z → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hp : Measurable p)
    (h : ∀ᵐ q ∂μ.prod (ν.prod τ),
      ‖v q‖ₑ ≤ p q.2 + (∫⁻ t, a (t,q.2) ∂μ) ∧
      ‖v q‖ₑ ≤ (∫⁻ t, b (q.1,t,q.2.2) ∂ν) ∧
      ‖v q‖ₑ ≤ ∫⁻ t, c (q.1,q.2.1,t) ∂τ) :
    eLpNorm v (3 / 2) (μ.prod (ν.prod τ)) ≤
      (((∫⁻ y, p y ∂ν.prod τ) + ∫⁻ q, a q ∂μ.prod (ν.prod τ)) *
       (∫⁻ q, b q ∂μ.prod (ν.prod τ)) * ∫⁻ q, c q ∂μ.prod (ν.prod τ)) ^ (1 / 3 : ℝ) := by
  let A := fun y ↦ p y + (∫⁻ t, a (t,y) ∂μ)
  let B := fun q : X × Z ↦ ∫⁻ t, b (q.1,t,q.2) ∂ν
  let C := fun q : X × Y ↦ ∫⁻ t, c (q.1,q.2,t) ∂τ
  have hA : Measurable A := hp.add ha.lintegral_prod_left'
  have hB : Measurable B := by unfold B; apply Measurable.lintegral_prod_right; fun_prop
  have hC : Measurable C := by unfold C; apply Measurable.lintegral_prod_right; fun_prop
  have hA' : (∫⁻ y, A y ∂ν.prod τ) =
      (∫⁻ y, p y ∂ν.prod τ) + ∫⁻ q, a q ∂μ.prod (ν.prod τ) := by
    rw [lintegral_prod _ ha.aemeasurable, lintegral_lintegral_swap (f := fun x y ↦ a (x,y))
      ha.aemeasurable, ← lintegral_add_left hp]
  have hB' : (∫⁻ y, B y ∂μ.prod τ) = ∫⁻ q, b q ∂μ.prod (ν.prod τ) := by
    rw [lintegral_prod _ hB.aemeasurable, lintegral_prod _ hb.aemeasurable]
    apply lintegral_congr
    intro x
    have hm : Measurable fun y ↦ b (x,y) := by fun_prop
    rw [lintegral_prod _ hm.aemeasurable]
    exact lintegral_lintegral_swap (f := fun z y ↦ b (x,y,z)) (by fun_prop)
  have hC' : (∫⁻ y, C y ∂μ.prod ν) = ∫⁻ q, c q ∂μ.prod (ν.prod τ) := by
    rw [← (measurePreserving_prodAssoc μ ν τ).lintegral_comp hc]
    exact (lintegral_prod _ (hc.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable).symm
  have hv : (∫⁻ q, ‖v q‖ₑ ^ (3 / 2 : ℝ) ∂μ.prod (ν.prod τ)) ≤
      ((∫⁻ p, A p ∂ν.prod τ) * (∫⁻ p, B p ∂μ.prod τ) *
        ∫⁻ p, C p ∂μ.prod ν) ^ (1 / 2 : ℝ) := by
    refine le_trans (lintegral_mono_ae ?_) (triple μ ν τ hA hB hC)
    filter_upwards [h] with q hq
    rw [show (3 / 2 : ℝ) = ↑(3 : ℕ) * (1 / 2 : ℝ) by norm_num,
      ENNReal.rpow_natCast_mul, pow_succ, sq]
    exact ENNReal.rpow_le_rpow (mul_le_mul' (mul_le_mul' hq.1 hq.2.1) hq.2.2) (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness),
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  apply (ENNReal.rpow_le_rpow hv (by norm_num : (0 : ℝ) ≤ 1 / (3 / 2 : ℝ))).trans
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / (3 / 2)) = 1 / 3 by norm_num,
    hA', hB', hC']

end Curvature.Sobolev.Grid
