import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Background results for the signed sum

Remark `st:ff136-1:background`. One theorem for each item. The scalars are real or
complex, and the inner product is linear in its first argument in the notation of the
text, that is `inner w z` in mathlib.
-/

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.Background

section Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {𝕜 : Type*} [RCLike 𝕜]

/-- Item (1), the class of a square integrable function. -/
theorem classes (f : Lp ℂ 2 μ) : StronglyMeasurable f ∧ Measurable f ∧ MemLp f 2 μ :=
  ⟨Lp.stronglyMeasurable f,(Lp.stronglyMeasurable f).measurable,Lp.memLp f⟩

/-- Item (1), measurability, almost everywhere equality and restriction. -/
theorem functions : (∀ {f : X → 𝕜} {s : Set X}, Measurable f → MeasurableSet s →
      Measurable (s.indicator f)) ∧
    (∀ {f : X → 𝕜}, Measurable f → AEStronglyMeasurable f μ) ∧
    (∀ {f g : X → 𝕜}, MemLp f 2 μ → f =ᵐ[μ] g → MemLp g 2 μ) ∧
    (∀ {f : X → 𝕜} (s : Set X), MemLp f 2 μ → MemLp f 2 (μ.restrict s)) ∧
    (∀ {f : X → 𝕜} (hf : MemLp f 2 μ), hf.toLp f =ᵐ[μ] f) ∧
    ∀ {f : X → 𝕜}, AEStronglyMeasurable f μ →
      (MemLp f 2 μ ↔ Integrable (fun x => ‖f x‖ ^ 2) μ) :=
  ⟨fun hf hs => hf.indicator hs,fun hf => hf.aestronglyMeasurable,fun hf h => hf.ae_eq h,
    fun s hf => hf.restrict s,fun hf => hf.coeFn_toLp,fun hf => memLp_two_iff_integrable_sq_norm hf⟩

/-- Item (2), the inner product of two classes. -/
theorem inner_classes (f g : Lp ℂ 2 μ) : Integrable (fun x => inner ℂ (f x) (g x)) μ ∧
    inner ℂ f g = ∫ x, inner ℂ (f x) (g x) ∂μ ∧
    (inner ℂ f g).re = (inner ℂ g f).re ∧ (inner ℂ f f).re = ‖f‖ ^ 2 :=
  ⟨L2.integrable_inner f g,L2.inner_def f g,inner_re_symm (𝕜 := ℂ) f g,
    (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm⟩

/-- Item (2) on scalars. -/
theorem inner_scalars (z w : ℂ) : inner ℂ w z = z * starRingEnd ℂ w ∧
    (inner ℂ w z).re = (inner ℂ z w).re ∧ (inner ℂ z z).re = ‖z‖ ^ 2 :=
  ⟨RCLike.inner_apply w z,inner_re_symm (𝕜 := ℂ) w z,(norm_sq_eq_re_inner (𝕜 := ℂ) z).symm⟩

/-- Item (2), real parts and almost everywhere equality. -/
theorem integrals : (∀ {f : X → ℂ}, Integrable f μ → ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re) ∧
    (∀ {f g : X → ℂ}, f =ᵐ[μ] g → ∫ x, f x ∂μ = ∫ x, g x ∂μ) ∧
    ∀ {f g : X → ℂ}, Integrable f μ → f =ᵐ[μ] g → Integrable g μ :=
  ⟨fun hf => integral_re hf,fun h => integral_congr_ae h,fun hf h => hf.congr h⟩

/-- Item (3), domination, positivity and finite sums. -/
theorem sums : (∀ {f : X → 𝕜} {g : X → ℝ}, Integrable g μ → AEStronglyMeasurable f μ →
      (∀ᵐ x ∂μ, ‖f x‖ ≤ g x) → Integrable f μ) ∧
    (∀ {f : X → ℝ}, 0 ≤ f → 0 ≤ ∫ x, f x ∂μ) ∧
    (∀ {f g : X → 𝕜}, Integrable f μ → Integrable g μ →
      Integrable (f + g) μ ∧ ∫ x, f x + g x ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ) ∧
    ∀ {ι : Type*} (s : Finset ι) {f : ι → X → 𝕜}, (∀ i ∈ s, Integrable (f i) μ) →
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  ⟨fun hg hf h => hg.mono' hf h,fun h => integral_nonneg h,
    fun hf hg => ⟨hf.add hg,integral_add hf hg⟩,fun s _ h => integral_finsetSum s h⟩

/-- Item (4), s-finite measures and their restriction to any set. -/
theorem sfinite [SFinite μ] : ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧
    μ = Measure.sum m ∧ ∀ E : Set X, μ.restrict E = Measure.sum (fun n => (m n).restrict E) ∧
      ∀ n, IsFiniteMeasure ((m n).restrict E) ∧ (m n).restrict E ≤ m n := by
  obtain ⟨m,hm,h⟩ := SFinite.out' (μ := μ)
  refine ⟨m,hm,h,fun E => ⟨?_,fun n => ⟨inferInstance,Measure.restrict_le_self⟩⟩⟩
  conv_lhs => rw [h]
  exact Measure.restrict_sum_of_countable m E

theorem sfinite_products : (∀ (μ : Measure X) [SigmaFinite μ], SFinite μ) ∧
    (∀ (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν], SFinite (μ.prod ν)) ∧
    ∀ (μ : Measure X) [SFinite μ] (w : X → ℝ≥0∞), SFinite (μ.withDensity w) :=
  ⟨fun _ => inferInstance,fun _ _ => inferInstance,fun _ _ _ => inferInstance⟩

/-- Item (4), iterated integrals. The inner integral of a section that is not integrable
is zero. -/
theorem iterated [SFinite μ] [SFinite ν] {f : X × Y → ℂ} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x,y) ∂ν ∂μ ∧
    ∫ z, f z ∂μ.prod ν = ∫ y, ∫ x, f (x,y) ∂μ ∂ν ∧
    ∀ x, ¬ Integrable (fun y => f (x,y)) ν → ∫ y, f (x,y) ∂ν = 0 :=
  ⟨integral_prod f hf,integral_prod_symm f hf,fun _ h => integral_undef h⟩

end Measure

/-- Item (5), finite real sums. -/
theorem finite_sums {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (∀ (e : ι ≃ κ) (f : ι → ℝ) (g : κ → ℝ), (∀ i, f i = g (e i)) → ∑ i, f i = ∑ k, g k) ∧
    (∀ f : ι × κ → ℝ, ∑ z, f z = ∑ i, ∑ k, f (i,k)) ∧
    (∀ f : Bool → ℝ, ∑ a, f a = f true + f false) ∧
    (∀ f g : ι → ℝ, (∀ i, f i ≤ g i) → ∑ i, f i ≤ ∑ i, g i) ∧
    (∀ f g : ι → ℝ, ∑ i, (f i + g i) = (∑ i, f i) + ∑ i, g i) ∧
    ∀ (a : ℝ) (f : ι → ℝ), a * ∑ i, f i = ∑ i, a * f i ∧ (∑ i, f i) * a = ∑ i, f i * a :=
  ⟨fun e _ _ h => Fintype.sum_equiv e _ _ h,Fintype.sum_prod_type,Fintype.sum_bool,
    fun _ _ h => Finset.sum_le_sum fun i _ => h i,fun _ _ => Finset.sum_add_distrib,
    fun _ _ => ⟨Finset.mul_sum _ _ _,Finset.sum_mul _ _ _⟩⟩

section Borel

local notation "R₃" => EuclideanSpace ℝ (Fin 3)

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Item (6), measurable sets. -/
theorem measurable_sets : (∀ x : R₃, MeasurableSet {x}) ∧ (∀ x : ℝ, MeasurableSet {x}) ∧
    (∀ z : ℂ, MeasurableSet {z}) ∧ (∀ w : sphere (0:R₃) 1, MeasurableSet {w}) ∧
    (∀ a b : ℝ, MeasurableSet (Icc a b)) ∧
    (∀ {s t : Set X}, MeasurableSet s → MeasurableSet t → MeasurableSet (s ∩ t)) ∧
    ∀ {f : X → Y} {s : Set Y}, Measurable f → MeasurableSet s → MeasurableSet (f ⁻¹' s) :=
  ⟨.singleton,.singleton,.singleton,.singleton,fun _ _ => measurableSet_Icc,fun hs ht => hs.inter ht,
    fun hf hs => measurableSet_preimage hf hs⟩

/-- Item (6), measurable maps. -/
theorem measurable_maps : Measurable (id : X → X) ∧ (∀ y : Y, Measurable fun _ : X => y) ∧
    (∀ {p : X → Prop} [DecidablePred p] {f g : X → Y}, MeasurableSet {x | p x} → Measurable f →
      Measurable g → Measurable fun x => if p x then f x else g x) ∧
    ∀ {g : Y → Z} {f : X → Y}, Measurable g → Measurable f → Measurable (g ∘ f) :=
  ⟨measurable_id,fun _ => measurable_const,fun hp hf hg => hf.ite hp hg,fun hg hf => hg.comp hf⟩

/-- Item (6), algebraic operations and the lift of unit vectors to the sphere. -/
theorem measurable_algebra : (∀ {f : X → R₃}, Measurable f → Measurable fun x => ‖f x‖) ∧
    (∀ {f : X → ℂ}, Measurable f → Measurable fun x => ‖f x‖) ∧
    (∀ {f : X → ℝ}, Measurable f → Measurable fun x => (f x)⁻¹) ∧
    (∀ {f g : X → ℝ}, Measurable f → Measurable g → Measurable fun x => f x * g x) ∧
    (∀ {f : X → ℝ} {g : X → R₃}, Measurable f → Measurable g → Measurable fun x => f x • g x) ∧
    ∀ {f : X → R₃}, Measurable f → ∀ h : ∀ x, ‖f x‖ = 1,
      Measurable fun x => (⟨f x,mem_sphere_zero_iff_norm.mpr (h x)⟩ : sphere (0:R₃) 1) :=
  ⟨fun hf => hf.norm,fun hf => hf.norm,fun hf => hf.inv,fun hf hg => hf.mul hg,
    fun hf hg => hf.smul hg,fun hf _ => hf.subtype_mk⟩

end Borel

/-- Item (7), Euclidean balls and norms. -/
theorem euclidean (n : ℕ) :
    (∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), IsCompact (closedBall x r)) ∧
    (∀ v : EuclideanSpace ℝ (Fin n), 0 < ‖v‖ ↔ v ≠ 0) ∧
    (∀ (a : ℝ) (v : EuclideanSpace ℝ (Fin n)), ‖a • v‖ = |a| * ‖v‖) ∧
    (∀ v w : EuclideanSpace ℝ (Fin n), ‖v - w‖ = ‖w - v‖) ∧
    ∀ a : ℝ, 0 ≤ a → |a| = a ∧ √a ^ 2 = a :=
  ⟨fun x r => isCompact_closedBall x r,fun _ => norm_pos_iff,
    fun a v => (norm_smul a v).trans (by rw [Real.norm_eq_abs]),norm_sub_rev,
    fun _ h => ⟨abs_of_nonneg h,Real.sq_sqrt h⟩⟩

/-- Item (8), complex numbers and real powers. -/
theorem scalars : (∀ z w : ℂ, ‖z + w‖ ≤ ‖z‖ + ‖w‖ ∧ ‖z - w‖ ≤ ‖z‖ + ‖w‖ ∧
      (z + w).re = z.re + w.re ∧ z.re ≤ ‖z‖) ∧
    (∀ a b : ℝ, |a| ≤ b → a ≤ b) ∧
    ∀ x : ℝ, 1 ≤ x → (∀ a b : ℝ, a ≤ b → 0 ≤ x ^ a ∧ x ^ a ≤ x ^ b) ∧ x ^ (0:ℝ) = 1 :=
  ⟨fun z w => ⟨norm_add_le z w,norm_sub_le z w,Complex.add_re z w,Complex.re_le_norm z⟩,
    fun _ _ h => le_of_abs_le h,fun x hx => ⟨fun a _ h =>
      ⟨Real.rpow_nonneg (zero_le_one.trans hx) a,Real.rpow_le_rpow_of_exponent_le hx h⟩,
      Real.rpow_zero x⟩⟩

end Curvature.Aggregation.Background
