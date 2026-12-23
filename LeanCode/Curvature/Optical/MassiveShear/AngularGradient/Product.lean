import Curvature.Optical.MassiveShear.Transverse.Parts

/-!
# Products of order `-1/2`

For `st:fd116-2:angular-gradient`. A continuous function which is at most the product of an `L²`
and an `L⁴` function plus an `L²` function is bounded in `H^{-1/2}`. This is the dual form of the
embedding of `L^{4/3}` and `L²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.AngularGradient

open CutTrace (Weak)
open Sharp (X)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)
open Transverse (Sized triple_integral pair_integral)

/-- The constant of the plane embedding into `L⁴`. -/
def fourCost : ℝ := Sharp.PlaneSobolev.C (1/2)

theorem fourCost_pos : 0 < fourCost := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range

/-- The norms of a compact test in the plane. -/
theorem test_norms (φ : Test 2 ℂ) :
    Sized 2 (fun y => ‖φ y‖) ‖Hs.ofSchwartz (1/2) (schwartz φ)‖ ∧
      Sized 4 (fun y => ‖φ y‖) (fourCost * ‖Hs.ofSchwartz (1/2) (schwartz φ)‖) := by
  have h₁ : ⇑(Hs.physical Sharp.PlaneSobolev.half_range.1.le
      (Hs.ofSchwartz (1/2) (schwartz φ))) =ᵐ[volume] φ := by
    rw [Hs.physical_ofSchwartz]
    exact SchwartzMap.coeFn_toLp (schwartz φ) 2 volume
  refine ⟨⟨φ.continuous.norm,norm_nonneg _,?_⟩,φ.continuous.norm,
    mul_nonneg fourCost_pos.le (norm_nonneg _),?_⟩
  · rw [eLpNorm_norm,← eLpNorm_congr_ae h₁,← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le _ _)
  · have h₂ := Sharp.PlaneSobolev.four (Hs.ofSchwartz (1/2) (schwartz φ))
    rw [eLpNorm_congr_ae h₁,← ofReal_norm] at h₂
    rw [eLpNorm_norm]
    exact h₂.trans_eq (ENNReal.ofReal_mul fourCost_pos.le).symm

/-- A bound by a product and a square integrable function gives a bound of order `-1/2`. -/
theorem weak_product {f a b c : X → ℝ} {A B E : ℝ} (hf : Continuous f) (ha : Sized 2 a A)
    (hb : Sized 4 b B) (hc : Sized 2 c E) (h : ∀ y, |f y| ≤ |a y| * |b y| + |c y|) :
    Weak (-(1/2)) f (fourCost*A*B + E) := by
  refine ⟨add_nonneg (mul_nonneg (mul_nonneg fourCost_pos.le ha.nonneg) hb.nonneg) hc.nonneg,hf,
    fun φ => ?_⟩
  rw [neg_neg]
  obtain ⟨h₂,h₄⟩ := test_norms φ
  set N := ‖Hs.ofSchwartz (1/2) (schwartz φ)‖
  let H₁ (y : X) : ℂ := ((‖φ y‖ * (|a y| * |b y|) : ℝ) : ℂ)
  let H₂ (y : X) : ℂ := ((‖φ y‖ * |c y| : ℝ) : ℂ)
  have k₁ (y : X) : ‖H₁ y‖ = ‖φ y‖ * (|a y| * |b y|) := by
    change ‖((‖φ y‖ * (|a y| * |b y|) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have k₂ (y : X) : ‖H₂ y‖ = ‖φ y‖ * |c y| := by
    change ‖((‖φ y‖ * |c y| : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have cφ : HasCompactSupport fun y => ‖φ y‖ := φ.hasCompactSupport.norm
  have c₁ : Continuous fun y => ‖φ y‖ * (|a y| * |b y|) :=
    φ.continuous.norm.mul (ha.continuous.abs.mul hb.continuous.abs)
  have c₂ : Continuous fun y => ‖φ y‖ * |c y| := φ.continuous.norm.mul hc.continuous.abs
  have i₁ : Integrable fun y => ‖φ y‖ * (|a y| * |b y|) :=
    c₁.integrable_of_hasCompactSupport cφ.mul_right
  have i₂ : Integrable fun y => ‖φ y‖ * |c y| := c₂.integrable_of_hasCompactSupport cφ.mul_right
  have e₁ : ∫ y, ‖φ y‖ * (|a y| * |b y|) ≤ fourCost*N*A*B := by
    have h₅ := triple_integral (H := H₁) h₄.continuous.aestronglyMeasurable
      ha.continuous.aestronglyMeasurable hb.continuous.aestronglyMeasurable h₄.nonneg ha.nonneg
        hb.nonneg h₄.bound ha.bound hb.bound fun y => by
          rw [k₁,norm_mul,norm_mul,norm_norm,Real.norm_eq_abs,Real.norm_eq_abs]
          exact (by ring : ‖φ y‖ * (|a y| * |b y|) = ‖φ y‖ * |b y| * |a y|).le
    have h₆ : ∫ y, H₁ y = ((∫ y, ‖φ y‖ * (|a y| * |b y|) : ℝ) : ℂ) := integral_ofReal
    rw [h₆,Complex.norm_real] at h₅
    exact (le_abs_self _).trans h₅
  have e₂ : ∫ y, ‖φ y‖ * |c y| ≤ N*E := by
    have h₅ := pair_integral (H := H₂) h₂ hc fun y => by
      rw [k₂,norm_mul,norm_norm,Real.norm_eq_abs]
    have h₆ : ∫ y, H₂ y = ((∫ y, ‖φ y‖ * |c y| : ℝ) : ℂ) := integral_ofReal
    rw [h₆,Complex.norm_real] at h₅
    exact (le_abs_self _).trans h₅
  calc ‖CutTrace.test f φ‖ ≤ ∫ y, ‖φ y * (f y : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (‖φ y‖ * (|a y| * |b y|) + ‖φ y‖ * |c y|) := by
      refine integral_mono (CutTrace.integrable_test hf φ).norm (i₁.add i₂) fun y => ?_
      change ‖φ y * (f y : ℂ)‖ ≤ ‖φ y‖ * (|a y| * |b y|) + ‖φ y‖ * |c y|
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_add]
      exact mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)
    _ = (∫ y, ‖φ y‖ * (|a y| * |b y|)) + ∫ y, ‖φ y‖ * |c y| := integral_add i₁ i₂
    _ ≤ fourCost*N*A*B + N*E := add_le_add e₁ e₂
    _ = _ := by ring

end Curvature.Optical.MassiveShear.AngularGradient
