import Curvature.Exterior.GreenLapse.Abstract.Far

/-!
# Local averages of the Green inverse

Lemma 70.15 (`st:fd094-1:green-lapse`). The near part uses the
first moment of the unit-source inverse. The far part uses the
separated-source estimate. The constant depends only on the Sobolev,
volume and cutoff bounds and is uniform in the averaging source.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests SobolevBound)
open Green (Source UnitSource inverse)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {S V K r B : ℝ} {D : Set M} {χ θ : tests M} {F q : Source hg}
local notation "μ" => volumeMeasure hg

theorem near (h : SobolevBound hg S) (hV : 0 ≤ V) (hr : 0 < r) (hB : 0 ≤ B)
    (hD : MeasurableSet D) (hv : μ D ≤ ENNReal.ofReal (V*r^3))
    (hb : ∀ᵐ x ∂μ, x ∈ D → F x ≤ B) (hq : UnitSource q) :
    (∫ x in D, F x * (inverse h q).value x ∂μ) ≤ firstCost S V * (r^2*B) := by
  obtain ⟨hu,bu⟩ := unit_first h hV hr hv hq
  have hi := (Green.rhs_pair h F (inverse h q) EventuallyEq.rfl EventuallyEq.rfl).1
  refine (integral_mono_ae hi.integrableOn (hu.const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hD,ae_restrict_of_ae hb,
      ae_restrict_of_ae (Green.inverse_nonneg h hq.nonnegative)] with x hx h₁ h₂
    exact mul_le_mul_of_nonneg_right (h₁ hx) h₂
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left bu hB).trans_eq (by ring)

theorem average (h : SobolevBound hg S) (hV : 0 ≤ V) (hK : 0 ≤ K) (hr : 0 < r)
    (hB : 0 ≤ B) (hD : MeasurableSet D) (hv : μ D ≤ ENNReal.ofReal (V*r^3))
    (hc : Cutoffs hg D r K χ θ) (hi : Integrable F μ) (hn : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hb : ∀ᵐ x ∂μ, x ∈ D → F x ≤ B) (hq : UnitSource q)
    (hχq : ∀ᵐ x ∂μ, χ.val x * q x = q x) (hθq : ∀ᵐ x ∂μ, θ.val x * q x = 0) :
    (∫ x, q x * (inverse h F).value x ∂μ) ≤
      cost S V K * (r^2*B + (∫ x, F x ∂μ)/r) := by
  have hp := (Green.rhs_pair h F (inverse h q) EventuallyEq.rfl EventuallyEq.rfl).1
  rw [Green.inverse_symm h F q,← integral_add_compl hD hp,mul_add (cost S V K)]
  have h₁ : 0 ≤ firstCost S V := by unfold firstCost; positivity
  have h₂ : 0 ≤ 4*K^2*squareCost S V :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) (by unfold squareCost; positivity)
  refine add_le_add ((near h hV hr hB hD hv hb hq).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))) ((far h hV hr hD hv hc hq hχq hθq hi hn).trans
      (mul_le_mul_of_nonneg_right ?_ (div_nonneg (integral_nonneg_of_ae hn) hr.le)))
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right h₂)
  exact le_add_of_nonneg_left (add_nonneg zero_le_one h₁)

end Curvature.Exterior.GreenLapse
