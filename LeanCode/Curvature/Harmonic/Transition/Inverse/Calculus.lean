import Curvature.Harmonic.Transition.Inverse.Basic
import Curvature.Harmonic.FixedChart.Inverse
import Mathlib.Tactic.NoncommRing

/-!
# Ordered derivatives of inverse coefficients

In Step 2 of `st:fd019-2:atlas`, the order of factors matters for both
products of two first derivatives, with no interchange of the two
differentiation slots. The bound at the identity uses the tolerance
of the sampled charts.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open RicciCoordinates (Metric₂ Mat part Comparable Region₃)
open FixedChart (MetricField Strong)

variable {Ω : Region₃} {x : X} {g f : MetricField} {ε : ℝ}

theorem inverse_sub_one_19 (h : Comparable Ω (Real.exp ε) g)
    (he : 0 < ε) (he' : ε ≤ 1/20) (hx : x ∈ Ω) :
    ‖(g x)⁻¹ - 1‖ ≤ Real.sqrt 3 / 19 ∧ Real.sqrt 3 / 19 < 1 / 2 := by
  have hb : Real.exp ε - 1 ≤ 1/19 := by
    have hu : Real.exp ε ≤ 20/19 := by
      refine (Real.exp_bound_div_one_sub_of_interval he.le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  constructor
  · rw [← mul_one_div]
    exact (FixedChart.inverse_sub_one h hx).trans
      (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  · have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith

private theorem part_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    part k (fun y => f y * g y) x = f x * part k g x + part k f x * g x := by
  rw [part, fderiv_fun_mul' hf hg]
  rfl

theorem inverse_second {U : Set X} (h : Metric₂ g U) (hx : x ∈ U) (k i : Fin 3) :
    part k (part i (fun y => (g y)⁻¹)) x =
      (g x)⁻¹ * part k g x * (g x)⁻¹ * part i g x * (g x)⁻¹ +
      (g x)⁻¹ * part i g x * (g x)⁻¹ * part k g x * (g x)⁻¹ -
      (g x)⁻¹ * part k (part i g) x * (g x)⁻¹ := by
  have he : part i (fun y => (g y)⁻¹) =ᶠ[𝓝 x]
      fun y => -((g y)⁻¹ * part i g y * (g y)⁻¹) := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.inverse_part hy i
  have hi := h.inverse_diff hx
  have hd := h.part_diff hx i
  rw [part]
  erw [he.fderiv_eq (𝕜 := ℝ), fderiv_fun_neg]
  change -(part k (fun y => (g y)⁻¹ * part i g y * (g y)⁻¹) x) = _
  rw [part_mul (f := fun y => (g y)⁻¹ * part i g y) (hi.mul hd) hi, part_mul hi hd,
    h.inverse_part hx k]
  simp only [RicciCoordinates.D, RicciCoordinates.grad]
  noncomm_ring

private theorem matrix_product {μ : Measure X} {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    {A B : ℕ → MetricField} {a b : MetricField} (ha : Strong μ p A a) (hb : Strong μ q B b) :
    Strong μ r (fun n x => A n x * B n x) (fun x => a x * b x) := by
  refine Strong.matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Strong.sum fun k => (ha.entry i k).mul (hb.entry k j)

variable {U : Set X} {A : ℕ → MetricField} {B : MetricField}

theorem first_inverse_strong (hg : ∀ n, Metric₂ (A n) U) (hu : Metric₂ B U)
    (hA : Strong (volume.restrict U) ⊤ (fun n x => (A n x)⁻¹) (fun x => (B x)⁻¹))
    (h₁ : ∀ i, Strong (volume.restrict U) 6 (fun n => part i (A n)) (part i B))
    (i : Fin 3) :
    Strong (volume.restrict U) 6 (fun n => part i (fun x => (A n x)⁻¹))
      (part i (fun x => (B x)⁻¹)) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have hh := (matrix_product (r := 6) (matrix_product (r := 6) hA (h₁ i)) hA).const_smul (-1)
  simp only [neg_one_smul] at hh
  exact strong_of_eqOn hh hu.isOpen (fun n _ hx => ((hg n).inverse_part hx i).symm)
    (fun _ hx => (hu.inverse_part hx i).symm)

theorem second_inverse_strong [IsFiniteMeasure (volume.restrict U)]
    (hg : ∀ n, Metric₂ (A n) U) (hu : Metric₂ B U)
    (hA : Strong (volume.restrict U) ⊤ (fun n x => (A n x)⁻¹) (fun x => (B x)⁻¹))
    (h₁ : ∀ i, Strong (volume.restrict U) 6 (fun n => part i (A n)) (part i B))
    (h₂ : ∀ k i, Strong (volume.restrict U) 2
      (fun n => part k (part i (A n))) (part k (part i B)))
    (k i : Fin 3) :
    Strong (volume.restrict U) 2 (fun n => part k (part i (fun x => (A n x)⁻¹)))
      (part k (part i (fun x => (B x)⁻¹))) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  haveI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have h₃ (l m : Fin 3) := matrix_product (r := 3)
    (matrix_product (r := 3)
      (matrix_product (r := 6) (matrix_product (r := 6) hA (h₁ l)) hA) (h₁ m)) hA
  have hsum := ((h₃ k i).add (h₃ i k)).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3) (by norm_num)
  have he := matrix_product (r := 2) (matrix_product (r := 2) hA (h₂ k i)) hA
  exact strong_of_eqOn (hsum.sub he) hu.isOpen
    (fun n _ hx => (inverse_second (hg n) hx k i).symm)
    (fun _ hx => (inverse_second hu hx k i).symm)

end Curvature.Harmonic.Transition
