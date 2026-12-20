import Curvature.Elliptic.QuotientEnergy.Identity
import Mathlib.MeasureTheory.Function.Holder

/-!
# Bounded forms on the Euclidean energy space

For `st:fd007-1:window-energy`, take L∞ of the operator representing
the matrix, so its essential bound is the operator norm. The source
space has the sum norm and retains its two different integrability
exponents. Both assignments are continuous linear maps on the full
spaces of classes, independently of any equation on tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.WindowEnergy

open Sobolev Homogeneous

abbrev Energy := Elliptic.DotH1 ℝ ℝ
abbrev Dual := StrongDual ℝ Energy
abbrev Coeff := Lp (Point →L[ℝ] Point) ⊤ (volume : Measure Point)
abbrev Lower := Lp ℝ (6/5) (volume : Measure Point)
abbrev Source := WithLp 1 (L2Field Point × Lower)

-- Fix the normed-space instance used by iterated continuous duals.
scoped instance energyNormed : NormedSpace ℝ Energy := inferInstance
local instance dualGroup : NormedAddCommGroup Dual := inferInstance
local instance dualSemi : SeminormedAddCommGroup Dual := dualGroup.toSeminormedAddCommGroup
local instance dualNormed : NormedSpace ℝ Dual := inferInstance

scoped instance : Fact (1 ≤ (6/5 : ℝ≥0∞)) :=
  ⟨(ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inr (by simp))).mpr (by norm_num)⟩

scoped instance : ENNReal.HolderConjugate (6/5) 6 :=
  ENNReal.HolderConjugate.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩

def gradientL : Energy →L[ℝ] L2Field Point :=
  (gradientClosure ℝ ℝ).subtypeL ∘L
    (equivalence ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

def valueL : Energy →L[ℝ] L6Field ℝ :=
  J ℝ ∘L (equivalence ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem gradientL_apply (u : Energy) : gradientL u = u.gradient := rfl
theorem valueL_apply (u : Energy) : valueL u = u.value := u.value_toCompletion

def gradientPair : L2Field Point →L[ℝ] Dual :=
  (ContinuousLinearMap.compL ℝ Energy (L2Field Point) ℝ).flip gradientL ∘L
    (innerSL ℝ (E := L2Field Point))

theorem gradientPair_apply (P : L2Field Point) (v : Energy) :
    gradientPair P v = ⟪P,v.gradient⟫ := rfl

def scalarPair : Lower →L[ℝ] Dual :=
  (ContinuousLinearMap.compL ℝ Energy (L6Field ℝ) ℝ).flip valueL ∘L
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (6/5) 6

theorem scalarPair_apply (z : Lower) (v : Energy) :
    scalarPair z v = ∫ x, z x * v.value x := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (6/5) 6 z (valueL v) = _
  rw [valueL_apply, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

theorem scalarPair_bound (z : Lower) (v : Energy) :
    ‖scalarPair z v‖ ≤ ‖z‖ * (S₃ * ‖v‖) := by
  have he : scalarPair z v = ∫ x, (z • v.value : Lp ℝ 1 (volume : Measure Point)) x := by
    rw [scalarPair_apply]
    exact integral_congr_ae (Lp.coeFn_lpSMul (r := 1) z v.value).symm
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← L1.norm_eq_integral_norm]
  exact (Lp.norm_smul_le (r := 1) z v.value).trans
    (mul_le_mul_of_nonneg_left v.value_bound (norm_nonneg _))

/-- The signed source from a vector field and a lower-order scalar. -/
def functional : Source →L[ℝ] Dual :=
  -(gradientPair ∘L WithLp.fstL 1 ℝ _ _) - (scalarPair ∘L WithLp.sndL 1 ℝ _ _)

theorem functional_apply (d : Source) (v : Energy) :
    functional d v = -(∫ x, ⟪d.fst x, v.gradient x⟫) - ∫ x, d.snd x * v.value x := by
  change -(gradientPair d.fst v) - scalarPair d.snd v = _
  rw [gradientPair_apply, L2.inner_def, scalarPair_apply]

theorem functional_bound (d : Source) : ‖functional d‖ ≤ ‖d.fst‖ + S₃ * ‖d.snd‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (mul_nonneg S₃_pos.le (norm_nonneg _)))
  intro v
  change ‖-(gradientPair d.fst v) - scalarPair d.snd v‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, gradientPair_apply, add_mul, mul_assoc S₃, mul_left_comm S₃]
  exact add_le_add (norm_inner_le_norm (𝕜 := ℝ) d.fst v.gradient) (scalarPair_bound _ _)

theorem norm_functional_le : ‖functional‖ ≤ max 1 S₃ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _))
  intro d
  rw [WithLp.prod_norm_eq_of_L1,mul_add]
  exact (functional_bound d).trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _)
    (le_max_left _ _)) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Action of an operator field on a gradient with the same L² exponent. -/
def action : Coeff →L[ℝ] L2Field Point →L[ℝ] L2Field Point :=
  (ContinuousLinearMap.id ℝ (Point →L[ℝ] Point)).holderL volume ⊤ 2 2

theorem action_ae (q : Coeff) (U : L2Field Point) :
    ⇑(action q U) =ᵐ[volume] (fun x => q x (U x)) :=
  (ContinuousLinearMap.id ℝ (Point →L[ℝ] Point)).coeFn_holder q U

theorem action_bound (q : Coeff) (U : L2Field Point) : ‖action q U‖ ≤ ‖q‖ * ‖U‖ := by
  have he := (ContinuousLinearMap.id ℝ (Point →L[ℝ] Point)).norm_holder_apply_apply_le
    (r := 2) q U
  rw [ContinuousLinearMap.norm_id, one_mul] at he
  exact he

/-- The assignment q ↦ S_q is defined without symmetry or ellipticity. -/
def operator : Coeff →L[ℝ] Energy →L[ℝ] Dual :=
  (ContinuousLinearMap.compL ℝ Energy (L2Field Point) Dual gradientPair) ∘L
    (ContinuousLinearMap.compL ℝ Energy (L2Field Point) (L2Field Point)).flip gradientL ∘L
      action

theorem operator_apply (q : Coeff) (u v : Energy) :
    operator q u v = ∫ x, ⟪q x (u.gradient x),v.gradient x⟫ := by
  change ⟪action q u.gradient,v.gradient⟫ = _
  rw [L2.inner_def]
  exact integral_congr_ae ((action_ae q u.gradient).mono fun _ hx =>
    congrArg (fun z => ⟪z,_⟫) hx)

theorem operator_bound (q : Coeff) (u v : Energy) :
    |operator q u v| ≤ ‖q‖ * ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm (action q u.gradient) v.gradient).trans
    (mul_le_mul_of_nonneg_right (action_bound q _) (norm_nonneg _))

theorem norm_operator_le : ‖operator‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [Real.norm_eq_abs]
  exact operator_bound q u v

end Curvature.Elliptic.WindowEnergy
