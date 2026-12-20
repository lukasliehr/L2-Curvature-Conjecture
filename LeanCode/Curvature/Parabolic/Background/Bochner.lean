import Curvature.Parabolic.ContinuousPrimitive
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Parabolic background on integration

Remark 20.3, `st:parabolic:background`. The continuous primitive, including
the convention on a singleton interval, is in `ContinuousPrimitive`.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Curvature.Parabolic

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞}

/-- `bg:019:1`. -/
theorem lp_complete [CompleteSpace E] [Fact (1 ≤ p)] : CompleteSpace (Lp E p μ) := by
  infer_instance

theorem lp_norm (u : Lp E p μ) : ‖u‖ = (eLpNorm u p μ).toReal := Lp.norm_def u

theorem extended_norm_finite (hp : 1 ≤ p) (hfin : p < ∞) (u : X → E) :
    eLpNorm u p μ = (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' hfin.ne

theorem extended_norm_top (u : X → E) :
    eLpNorm u ∞ μ = essSup (fun x => ‖u x‖ₑ) μ := eLpNorm_exponent_top

/-- `st:parabolic:bg-bochner`. The approximants converge outside one null set. -/
theorem ae_stronglyMeasurable_iff_simple {u : X → E} :
    AEStronglyMeasurable u μ ↔
      ∃ s : ℕ → SimpleFunc X E, ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (u x)) := by
  constructor
  · rintro ⟨v, ⟨s, hs⟩, huv⟩
    refine ⟨s, ?_⟩
    filter_upwards [huv] with x hx
    rw [hx]
    exact hs x
  · rintro ⟨s, hs⟩
    exact aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => ⇑(s n))
      (fun n => (s n).stronglyMeasurable.aestronglyMeasurable) hs

theorem measurable_pair_comp {G : Type*} [TopologicalSpace G] {u : X → E} {v : X → F}
    {B : E × F → G} (hB : Continuous B) (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => B (u x, v x)) μ :=
  hB.comp_aestronglyMeasurable (hu.prodMk hv)

theorem measurable_continuous_path {J : Type*} [TopologicalSpace J] [SecondCountableTopology J]
    [MeasurableSpace J] [OpensMeasurableSpace J] {u : J → E} (hu : Continuous u) :
    StronglyMeasurable u := hu.stronglyMeasurable

theorem integrable_iff {u : X → E} :
    Integrable u μ ↔ AEStronglyMeasurable u μ ∧ (∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) < ∞ :=
  and_congr_right fun _ => hasFiniteIntegral_iff_norm u

theorem integral_abs_small_sets {ι : Type*} {l : Filter ι} {A : ι → Set X} {G : X → ℝ}
    (hG : Integrable G μ) (hA : Tendsto (fun i => μ (A i)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in A i, |G x| ∂μ) l (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using hG.norm.tendsto_setIntegral_nhds_zero (s := A) hA

theorem inner_bound {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] (x y : E) :
    ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y

theorem integral_cauchy_schwarz {u v : X → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ‖u x‖ * ‖v x‖) μ ∧
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  refine ⟨hu.norm.integrable_mul hv.norm, ?_⟩
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
    integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := u) (g := v)
      Real.HolderConjugate.two_two (by simpa using hu) (by simpa using hv)

theorem interval_integrable {a b : ℝ} {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    {v : ℝ → E} (hv : ContinuousOn v (uIcc a b)) : IntervalIntegrable v ν a b :=
  hv.intervalIntegrable

variable [NormedSpace ℝ E]

/-- `bg:019:3`. Both integrability of the limit and convergence of the integrals. -/
theorem dominated_convergence {u : ℕ → X → E} {f : X → E} {G : X → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hG : Integrable G μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ G x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine ⟨hG.mono' (aestronglyMeasurable_of_tendsto_ae atTop hu hl) ?_,
    tendsto_integral_of_dominated_convergence G hu hG hb hl⟩
  filter_upwards [hl, ae_all_iff.mpr hb] with x hx hbx
  exact le_of_tendsto hx.norm (.of_forall hbx)

theorem integral_bound (v : X → E) : ‖∫ x, v x ∂μ‖ ≤ ∫ x, ‖v x‖ ∂μ :=
  norm_integral_le_integral_norm v

omit [NormedSpace ℝ E] in
theorem integrable_norm {v : X → E} (hv : Integrable v μ) :
    Integrable (fun x => ‖v x‖) μ := hv.norm

variable [CompleteSpace E]

theorem integral_linear [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F)
    {v : X → E} (hv : Integrable v μ) :
    Integrable (fun x => L (v x)) μ ∧ (∫ x, L (v x) ∂μ) = L (∫ x, v x ∂μ) :=
  ⟨L.integrable_comp hv, L.integral_comp_comm hv⟩

/-- `bg:019:4`. The exceptional set is independent of the base point. -/
theorem primitive_ae {a b : ℝ} {φ : ℝ → E} (h : IntervalIntegrable φ volume a b) :
    ∀ᵐ x : ℝ, x ∈ uIcc a b → ∀ c ∈ uIcc a b,
      HasDerivAt (fun t => ∫ r in c..t, φ r) (φ x) x :=
  h.ae_hasDerivAt_integral

theorem primitive_Ioo_ae {a b : ℝ} {φ : ℝ → E} (hab : a ≤ b)
    (h : IntegrableOn φ (Ioo a b) volume) :
    ∀ᵐ x : ℝ, x ∈ Ioo a b →
      HasDerivAt (fun t => ∫ r in a..t, (Ioo a b).indicator φ r) (φ x) x := by
  have hi : IntervalIntegrable ((Ioo a b).indicator φ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((integrable_indicator_iff measurableSet_Ioo).mpr h).integrableOn
  filter_upwards [primitive_ae hi] with x hx
  intro hx'
  simpa only [indicator_of_mem hx'] using hx
    (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx') a left_mem_uIcc

end Curvature.Parabolic
