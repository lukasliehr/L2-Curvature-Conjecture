import Curvature.Reduction.Size.Local
import Curvature.Geometry.MetricDefinitions.SpatialMeasure

/-!
# Extended sizes and classes of tensor sections

For `st:fm035-1:lp-size` the equivalence relation is equality of
the tensors almost everywhere. Measurability and finiteness of the
scalar length are used to define the norm on this quotient.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Reduction.Size

variable {X : Type*} [MeasurableSpace X] {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (L : ∀ x, V x ≃ₗ[ℝ] Dual ℝ (V x)) {r s : ℕ} (μ : Measure X)

abbrev Field (V : X → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] (r s : ℕ) :=
  ∀ x, Tensor (V x) r s

def length (F : Field V r s) (x : X) := Tensor.metricNorm (L x) (F x)

omit [MeasurableSpace X] in
theorem nonneg (F : Field V r s) (x : X) : 0 ≤ length L F x := Real.sqrt_nonneg _

omit [MeasurableSpace X] in
theorem scalar (F : Field V 0 0) (x : X) :
    length L F x = |Tensor.scalarEquiv (V x) (F x)| := Tensor.metricNorm_scalar _ _

omit [MeasurableSpace X] in
theorem orthonormal (F : Field V r s) (x : X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (V x)) (hb : ∀ i j, L x (b i) (b j) = if i = j then 1 else 0) :
    length L F x = √(∑ k, (Tensor.components b r s (F x) k)^2) := by
  rw [length,Tensor.metricNorm,Tensor.metricPair_ortho hb]
  simp only [sq]

def norm (p : ℝ≥0∞) (F : Field V r s) := eLpNorm (length L F) p μ

theorem finite_formula {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) (F : Field V r s) :
    norm L μ p F =
      (∫⁻ x, ENNReal.ofReal (length L F x ^ p.toReal) ∂μ) ^ (1 / p.toReal) := by
  rw [norm,eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' ht]
  apply congrArg (· ^ (1/p.toReal))
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_of_nonneg (nonneg L F x),
    ENNReal.ofReal_rpow_of_nonneg (nonneg L F x) ENNReal.toReal_nonneg]

theorem top_formula (F : Field V r s) :
    norm L μ ⊤ F = sInf {c | ∀ᵐ x ∂μ, ENNReal.ofReal (length L F x) ≤ c} := by
  rw [norm,eLpNorm_exponent_top,eLpNormEssSup,essSup_eq_sInf]
  congr 1
  ext c
  simp only [mem_setOf_eq,ae_iff,not_le,Real.enorm_of_nonneg (nonneg L F _)]

theorem norm_congr {F G : Field V r s} (p : ℝ≥0∞) (he : ∀ᵐ x ∂μ, F x = G x) :
    norm L μ p F = norm L μ p G :=
  eLpNorm_congr_ae (he.mono fun x hx => congrArg (Tensor.metricNorm (L x)) hx)

def Sections (p : ℝ≥0∞) (r s : ℕ) :=
  {F : Field V r s // Measurable (length L F) ∧ norm L μ p F < ⊤}

def same (p : ℝ≥0∞) (r s : ℕ) : Setoid (Sections L μ p r s) where
  r F G := ∀ᵐ x ∂μ, F.val x = G.val x
  iseqv := ⟨fun _ => .of_forall fun _ => rfl,fun h => h.mono fun _ hx => hx.symm,
    fun h k => (h.and k).mono fun _ hx => hx.1.trans hx.2⟩

abbrev Classes (p : ℝ≥0∞) (r s : ℕ) := Quotient (same L μ p r s)

def classSize {p : ℝ≥0∞} : Classes L μ p r s → ℝ :=
  Quotient.lift (fun F => (norm L μ p F.val).toReal)
    (fun _ _ h => congrArg ENNReal.toReal (norm_congr L μ p h))

theorem classSize_eq {p : ℝ≥0∞} (F : Sections L μ p r s) :
    ENNReal.ofReal (classSize L μ (Quotient.mk (same L μ p r s) F)) = norm L μ p F.val :=
  ENNReal.ofReal_toReal F.property.2.ne

theorem finite_class {p : ℝ≥0∞} (F : Field V r s)
    (hf : Measurable (length L F)) (hp : norm L μ p F < ⊤) :
    ∃ c : Classes L μ p r s, ENNReal.ofReal (classSize L μ c) = norm L μ p F :=
  ⟨Quotient.mk _ ⟨F,hf,hp⟩,classSize_eq L μ ⟨F,hf,hp⟩⟩

theorem measurable_power (F : Field V r s) (hf : Measurable (length L F)) (p : ℝ≥0∞) :
    Measurable fun x => ENNReal.ofReal (length L F x ^ p.toReal) :=
  (hf.pow_const _).ennreal_ofReal

end Curvature.Reduction.Size
