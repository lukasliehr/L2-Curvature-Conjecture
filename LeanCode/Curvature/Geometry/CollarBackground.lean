import Curvature.Geometry.HarmonicBackground.Topology
import Curvature.Hilbert.Background
import Curvature.Parabolic.Background.Calculus
import Curvature.Weighted.Components
import Curvature.Fourier.Background.Transforms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Compactness, integration and calculus for the collar

Remark `st:fd203-3:background`. For (1) use also
`HarmonicBackground.finite_cover` and `Parabolic.compact_maximum`.
In (2) `Weighted.eLpNorm_sq_coordinates` gives the squared L² norm as
the sum of the squares over an orthonormal array basis. For (3)
`GeometryBackground.chain` gives the chain rule.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.CollarBackground

/-! ## (1) Compactness in coordinate domains -/

theorem compact_criterion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S := by
  letI : ProperSpace E := Parabolic.proper_finite_dimensional
  exact Metric.isCompact_iff_isClosed_bounded

theorem interior_ball {E : Type*} [MetricSpace E] {S : Set E} {x : E}
    (ho : IsOpen S) (hx : x ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ S ∧ closedBall x (r/2) ⊆ S := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho x hx
  exact ⟨r, hr, h, (closedBall_subset_ball (half_lt_self hr)).trans h⟩

theorem compact_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (f '' K) := hK.image_of_continuousOn hf

theorem compact_closed {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) : IsClosed K := hK.isClosed

theorem compact_inter {X : Type*} [TopologicalSpace X] {K S : Set X}
    (hK : IsCompact K) (hS : IsClosed S) : IsCompact (K ∩ S) := hK.inter_right hS

/-! ## (2) Restricted volume, zero extension and estimates of lengths -/

theorem finite_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (h : Bornology.IsBounded U) : volume U < ⊤ := by
  letI := (Fourier.volume_haar E).2.1
  exact (measure_mono subset_closure).trans_lt h.isCompact_closure.measure_lt_top

theorem continuous_measurable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) : Measurable f := hf.measurable

section Integration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D U : Set X}

theorem extend_zero {E : Type*} [Zero E] [MeasurableSpace E] {u : D → E}
    (hd : MeasurableSet D) (hu : Measurable u) :
    ∃ v : X → E, Measurable v ∧ (∀ x : D, v x = u x) ∧ (∀ x ∉ D, v x = 0) := by
  classical
  refine ⟨fun x => if h : x ∈ D then u ⟨x,h⟩ else 0,
    hu.dite (g := fun _ => 0) measurable_const hd, ?_, ?_⟩
  · intro x
    simp [x.property]
  · intro x hx
    simp [hx]

/-- A Borel field on the domain suffices, regardless of the choice of
its ambient representative outside the domain. -/
theorem measurable_restriction {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {u : X → E}
    (hd : MeasurableSet D) (hu : Measurable (D.restrict u)) :
    AEStronglyMeasurable u (μ.restrict D) := by
  obtain ⟨v,hv,he,_⟩ := extend_zero hd hu
  exact hv.aestronglyMeasurable.congr
    ((ae_restrict_mem hd).mono fun x hx => he ⟨x,hx⟩)

theorem restricted_integral (μ : Measure X) (hD : MeasurableSet D) (f : X → ℝ≥0∞) :
    (∫⁻ x, D.indicator f x ∂μ) = ∫⁻ x in D, f x ∂μ := lintegral_indicator hD f

theorem compare_integrals (μ : Measure X) {f g : X → ℝ≥0∞} (h : f ≤ g) (hs : D ⊆ U) :
    (∫⁻ x in D, f x ∂μ) ≤ ∫⁻ x in U, g x ∂μ :=
  (lintegral_mono h).trans (lintegral_mono_set hs)

theorem constant_integral (μ : Measure X) (D : Set X) (c : ℝ≥0∞) :
    (∫⁻ _ in D, c ∂μ) = c * μ D := setLIntegral_const D c

theorem integral_arithmetic (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f)
    (g : X → ℝ≥0∞) (c : ℝ≥0∞) :
    (∫⁻ x, f x + g x ∂μ) = (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ ∧
    (∫⁻ x, c * f x ∂μ) = c * ∫⁻ x, f x ∂μ :=
  ⟨lintegral_add_left hf g, lintegral_const_mul c hf⟩

theorem dominated_square {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : X → E} {v : X → F} {b : ℝ} (hb : 0 ≤ b) (hu : AEStronglyMeasurable u μ)
    (hv : MemLp v 2 μ) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ b * ‖v x‖) :
    MemLp u 2 μ ∧ (eLpNorm u 2 μ).toReal ^ 2 ≤ b^2 * (eLpNorm v 2 μ).toReal ^ 2 := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.ne)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h 2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at he
  rw [← mul_pow]
  exact ⟨hv.of_le_mul hu h, pow_le_pow_left₀ ENNReal.toReal_nonneg he _⟩

theorem triangle {E : Type*} [NormedAddCommGroup E] {u v : X → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    MemLp (u + v) 2 μ ∧ (eLpNorm (u+v) 2 μ).toReal ≤
      (eLpNorm u 2 μ).toReal + (eLpNorm v 2 μ).toReal := by
  rw [← ENNReal.toReal_add hu.2.ne hv.2.ne]
  exact ⟨hu.add hv, ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.2.ne, hv.2.ne⟩)
    (eLpNorm_add_le hu.1 hv.1 (by norm_num))⟩

end Integration

theorem unit_interval_volume : volume (Icc (0:ℝ) 1) = 1 := by simp [Real.volume_Icc]

/-- Speeds are only constrained on the interval used for integration. -/
theorem bounded_speed {f : ℝ → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ Icc 0 C) :
    IntegrableOn f (Icc 0 1) volume ∧
    (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal C ∧
    (∫ t in Icc (0:ℝ) 1, f t) = (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (f t)).toReal ∧
    (∫ t in Icc (0:ℝ) 1, f t) ≤ C := by
  have hc := (hb 0 (left_mem_Icc.mpr zero_le_one)).1.trans (hb 0 (left_mem_Icc.mpr zero_le_one)).2
  have h : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), f t ∈ Icc 0 C :=
    (ae_restrict_mem measurableSet_Icc).mono hb
  have he : (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C)
      (h.mono fun _ ht => ENNReal.ofReal_le_ofReal ht.2)).trans_eq ?_
    rw [setLIntegral_const, unit_interval_volume, mul_one]
  have hi := integral_eq_lintegral_of_nonneg_ae (h.mono fun _ ht => ht.1) hf
  exact ⟨Integrable.of_bound hf C (h.mono fun _ ht =>
    (Real.norm_of_nonneg ht.1).trans_le ht.2), he, hi,
    hi.trans_le (ENNReal.toReal_le_of_le_ofReal hc he)⟩

theorem speed_comparison {f g : ℝ → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 1)))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t ∧ f t ≤ g t ∧ g t ≤ C) :
    (∫ t in Icc (0:ℝ) 1, f t) ≤ ∫ t in Icc (0:ℝ) 1, g t := by
  refine integral_mono_ae (bounded_speed (C := C) hf ?_).1
    (bounded_speed (C := C) hg ?_).1 ((ae_restrict_mem measurableSet_Icc).mono
      fun t ht => (hb t ht).2.1)
  · exact fun t ht => ⟨(hb t ht).1, (hb t ht).2.1.trans (hb t ht).2.2⟩
  · exact fun t ht => ⟨(hb t ht).1.trans (hb t ht).2.1, (hb t ht).2.2⟩

/-! ## (3) Smooth calculus, increments and logarithmic estimates -/

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem product_derivative {x : E} {u v : E → ℝ} {A B : E →L[ℝ] ℝ}
    (hu : HasFDerivAt u A x) (hv : HasFDerivAt v B x) :
    HasFDerivAt (u * v) (u x • B + v x • A) x := hu.mul hv

theorem sum_derivative {x : E} {ι : Type*} {S : Finset ι}
    {f : ι → E → F} {A : ι → E →L[ℝ] F} (h : ∀ i ∈ S, HasFDerivAt (f i) (A i) x) :
    HasFDerivAt (fun y => ∑ i ∈ S, f i y) (∑ i ∈ S, A i) x := HasFDerivAt.fun_sum h

theorem smooth_inverse {x : E} {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (f y)⁻¹) x := hf.inv hx

theorem smooth_sqrt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ Real.sqrt t :=
  Real.contDiffAt_sqrt ht.ne'

theorem derivative_norm (f : ℝ → E) (x : ℝ) :
    ‖fderiv ℝ f x‖ = ‖deriv f x‖ := norm_deriv_eq_norm_fderiv.symm

theorem interval_increment {f : ℝ → E} {a b u v B : ℝ}
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hd : ∀ t ∈ Icc a b, ‖deriv f t‖ ≤ B) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ‖f v - f u‖ ≤ B * |v-u| :=
  Hilbert.scalar_mean_value (convex_Icc a b) hf hd hu hv

theorem log_derivative {f : ℝ → ℝ} {x y : ℝ} (hf : HasDerivAt f y x) (hx : 0 < f x) :
    HasDerivAt (fun t => Real.log (f t)) (y / f x) x := hf.log hx.ne'

theorem exponential (x y : ℝ) :
    (Real.exp x ≤ Real.exp y ↔ x ≤ y) ∧ Real.exp (x+y) = Real.exp x * Real.exp y ∧
    (0 < x → Real.exp (Real.log x) = x) ∧ 0 < Real.exp x ∧ Real.exp 0 = 1 ∧
    Real.exp (-x) = 1 / Real.exp x :=
  ⟨Real.exp_le_exp, Real.exp_add x y, Real.exp_log, Real.exp_pos x, Real.exp_zero,
    by rw [Real.exp_neg, one_div]⟩

theorem cauchy_schwarz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) :
    |⟪v,w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w

end Calculus

/-! ## (4) and (5) Order witnesses and binomial coefficients -/

theorem extrema {S : Set ℝ} (hs : S.Nonempty) (b : ℝ) :
    (sInf S < b → ∃ x ∈ S, x < b) ∧ (b < sSup S → ∃ x ∈ S, b < x) :=
  ⟨exists_lt_of_csInf_lt hs, exists_lt_of_lt_csSup hs⟩

theorem larger_nat (x : ℝ) : ∃ n : ℕ, x < n := exists_nat_gt x

theorem binomial (n : ℕ) : ∑ k ∈ Finset.range (n+1), n.choose k = 2^n :=
  Nat.sum_range_choose n

end Curvature.CollarBackground
