import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Distribution functions, decreasing rearrangements and Lorentz spaces

Part 3, Definition 11.21 (`st:cz-a:lorentz`), and Part 6, Definition
31.16 (`st:strichartz-abs-a:lorentz-norms`). Use `EuclideanSpace 𝕜 ι` for
a finite array. For sections, pass the measurable magnitude as a map
to `ℝ≥0`. The pointwise formulas need no measurability on the total space
of the bundle. All sizes are extended, with real exponent `1 < p` in use.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Lorentz

variable {X E F : Type*} [MeasurableSpace X] [NNNorm E] [NNNorm F]

section Definitions
variable (μ : Measure X) (f : X → E)

/-- Strict superlevel distribution. Only nonnegative levels are used. -/
def distribution (a : ℝ) : ℝ≥0∞ := μ {x | a < ‖f x‖₊}

/-- Decreasing rearrangement on the positive ray, extended constantly to
the left of zero. An empty set of admissible levels gives infinity. -/
def rearrangement (t : ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : 0 ≤ a) (_ : distribution μ f a ≤ ENNReal.ofReal t), ENNReal.ofReal a

theorem antitone_distribution : Antitone (distribution μ f) :=
  fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx

theorem antitone_rearrangement : Antitone (rearrangement μ f) := by
  intro t s h
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun hd => ?_
  exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le
    (hd.trans (ENNReal.ofReal_le_ofReal h)) le_rfl))

theorem measurable_rearrangement : Measurable (rearrangement μ f) :=
  (antitone_rearrangement μ f).measurable

/-- The extended Lorentz `(p,1)` quantity. -/
def one (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (1 / p - 1)) * rearrangement μ f t

/-- The extended Lorentz `(p,∞)` quantity. -/
def weak (p : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (t ^ (1 / p)) * rearrangement μ f t

/-- The extended Lorentz `(p,2)` quantity with the real Lebesgue density `dt/t`. -/
def two (p : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ioi (0 : ℝ),
    (ENNReal.ofReal (t ^ (1 / p)) * rearrangement μ f t) ^ 2 / ENNReal.ofReal t) ^ (1/2 : ℝ)

end Definitions

variable {μ : Measure X} {f : X → E} {g : X → F}

/-- Equality of magnitudes suffices, even for different targets. -/
theorem distribution_congr (h : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) :
    distribution μ f = distribution μ g := by
  funext a
  apply measure_congr
  filter_upwards [h] with x hx
  exact congrArg (fun r : ℝ≥0 => a < r) hx

theorem rearrangement_congr (h : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) :
    rearrangement μ f = rearrangement μ g := by
  unfold rearrangement
  rw [distribution_congr h]

theorem one_congr (h : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) : one μ f = one μ g := by
  unfold one
  rw [rearrangement_congr h]

theorem weak_congr (h : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) : weak μ f = weak μ g := by
  unfold weak
  rw [rearrangement_congr h]

theorem two_congr (h : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) : two μ f = two μ g := by
  unfold two
  rw [rearrangement_congr h]

section Spaces
variable [TopologicalSpace E]

/-- The `L^{p,1}` classes. On Euclidean targets measurability implies
strong measurability, and every class has a measurable representative. -/
def LOne (μ : Measure X) (p : ℝ) : Set (X →ₘ[μ] E) := {u | one μ u p < ∞}

/-- The weak `L^p` classes. -/
def LWeak (μ : Measure X) (p : ℝ) : Set (X →ₘ[μ] E) := {u | weak μ u p < ∞}

/-- The `L^{p,2}` classes. -/
def LTwo (μ : Measure X) (p : ℝ) : Set (X →ₘ[μ] E) := {u | two μ u p < ∞}

theorem mk_mem (hf : AEStronglyMeasurable f μ) (p : ℝ) :
    (AEEqFun.mk f hf ∈ LOne μ p ↔ one μ f p < ∞) ∧
    (AEEqFun.mk f hf ∈ LWeak μ p ↔ weak μ f p < ∞) ∧
    (AEEqFun.mk f hf ∈ LTwo μ p ↔ two μ f p < ∞) := by
  have he : ∀ᵐ x ∂μ, ‖AEEqFun.mk f hf x‖₊ = ‖f x‖₊ :=
    (AEEqFun.coeFn_mk f hf).mono fun _ hx => congrArg nnnorm hx
  simp only [LOne, LWeak, LTwo, mem_setOf_eq, one_congr he, weak_congr he, two_congr he, and_self]

end Spaces

/-- The array convention with the Euclidean pointwise norm. -/
theorem array_distribution {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (μ : Measure X) (u : X → EuclideanSpace 𝕜 ι) (a : ℝ) :
    distribution μ u a = μ {x | a < Real.sqrt (∑ i, ‖u x i‖ ^ 2)} := by
  change μ {x | a < ‖u x‖} = _
  simp only [EuclideanSpace.norm_eq]

/-- The complex scalar representative of a magnitude in Definition 31.16. -/
theorem magnitude (μ : Measure X) {m : X → ℝ≥0} (hm : Measurable m) :
    let u : X → ℂ := fun x => (m x : ℝ)
    Measurable u ∧ (∀ x, ‖u x‖ = m x) ∧
    distribution μ u = distribution μ m ∧ rearrangement μ u = rearrangement μ m ∧
    one μ u = one μ m ∧ weak μ u = weak μ m ∧ two μ u = two μ m := by
  let u : X → ℂ := fun x => (m x : ℝ)
  have he (x : X) : ‖u x‖ = (m x : ℝ) := by simp [u]
  have h : ∀ᵐ x ∂μ, ‖u x‖₊ = ‖m x‖₊ := .of_forall fun x => NNReal.eq (he x)
  exact ⟨Complex.continuous_ofReal.measurable.comp (measurable_coe_nnreal_real.comp hm), he,
    distribution_congr h, rearrangement_congr h, one_congr h, weak_congr h, two_congr h⟩

/-- Absorb the density into the power of the positive variable. -/
theorem two_eq (μ : Measure X) (f : X → E) (p : ℝ) :
    two μ f p =
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (2 / p - 1)) * rearrangement μ f t ^ 2) ^ (1/2 : ℝ) := by
  unfold two
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [mul_pow, ENNReal.mul_div_right_comm,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_div_of_pos ht,
    ← Real.rpow_mul_natCast ht.le, Real.rpow_sub ht, Real.rpow_one,
    show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]

/-- The precise `(6,2)` normalization of Definition 31.16. -/
theorem six_two (μ : Measure X) (f : X → E) :
    two μ f 6 =
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-2/3 : ℝ)) * rearrangement μ f t ^ 2) ^ (1/2 : ℝ) := by
  rw [two_eq, show (2 / 6 - 1 : ℝ) = -2/3 by norm_num]

end Curvature.Lorentz
