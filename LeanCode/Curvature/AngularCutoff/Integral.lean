import Curvature.AngularCutoff.Norms
import Curvature.Fourier.Background.MixedIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Integral and summation bounds for finite-dimensional fields

Lemma `st:fm139-1:integral`. Minkowski's integral inequality is the mixed-norm
lemma for the swapped field. A series is the same integral for counting
measure on the natural numbers, applied to the whole series and to its tails.
The section essential supremum exceeds a constant exactly when the part of the
section above that constant has positive measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.AngularCutoff.Integral

variable (𝕜 : Type*) {X Y E : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {σ : Measure Y} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞}

include 𝕜 in
omit [MeasurableSpace E] [BorelSpace E] in
theorem fibre : CompleteSpace E ∧ SecondCountableTopology E := by
  letI := FiniteDimensional.proper_rclike 𝕜 E
  exact ⟨inferInstance, inferInstance⟩

include 𝕜 in
/-- Minkowski's integral inequality. Mathlib's Bochner integral is zero at a
section which is not integrable. -/
theorem minkowski [NormedSpace ℝ E] [SigmaFinite μ] [SigmaFinite σ] (hq : 1 ≤ q) (hq' : q < ⊤)
    {H : Y × X → E} (hH : Measurable H) (hM : ∫⁻ y, eLpNorm (fun x => H (y, x)) q μ ∂σ < ⊤) :
    let M := ∫⁻ y, eLpNorm (fun x => H (y, x)) q μ ∂σ
    let G := fun x => ∫⁻ y, ‖H (y, x)‖ₑ ∂σ
    let B := fun x => ∫ y, H (y, x) ∂σ
    (∀ᵐ x ∂μ, G x < ⊤) ∧ (∀ᵐ x ∂μ, Integrable (fun y => H (y, x)) σ) ∧
    (∀ x, ¬ Integrable (fun y => H (y, x)) σ → B x = 0) ∧
    eLpNorm G q μ ≤ M ∧ MemLp (fun x => (G x).toReal) q μ ∧
    (eLpNorm (fun x => (G x).toReal) q μ).toReal ≤ M.toReal ∧
    MemLp B q μ ∧ eLpNorm B q μ ≤ M ∧ (eLpNorm B q μ).toReal ≤ M.toReal := by
  obtain ⟨_, _⟩ := fibre 𝕜 (E := E)
  intro M G B
  have hm : AEStronglyMeasurable (fun z : X × Y => H (z.2, z.1)) (μ.prod σ) :=
    (hH.comp measurable_swap).aestronglyMeasurable
  have he : Fourier.mixedSize μ σ q (fun z : X × Y => H (z.2, z.1)) = M :=
    lintegral_congr fun y =>
      (eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hq).ne' hq'.ne).symm
  obtain ⟨-, ha, hi, hB, hG, h₁, h₂, h₃, h₄⟩ :=
    Fourier.mixed_integral hq hq' hm (he.trans_lt hM)
  rw [he] at h₂ h₄
  refine ⟨ha, hi, fun x hx => integral_undef hx, h₂, hG, ?_, hB, h₁.trans h₂, ?_⟩
  · exact (toReal_eLpNorm hG.1).trans_le h₄
  · exact ENNReal.toReal_mono hM.ne (h₁.trans h₂)

include 𝕜 in
/-- Interpolation of a measurable field with two finite endpoint norms. -/
theorem interpolation {a b : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : ENNReal.ofReal (1 - θ) / a + ENNReal.ofReal θ / b = q⁻¹) {U : X → E}
    (hU : Measurable U) (ha : eLpNorm U a μ < ⊤) (hb : eLpNorm U b μ < ⊤) :
    MemLp U q μ ∧
    (eLpNorm U q μ).toReal ≤ (eLpNorm U a μ).toReal ^ (1 - θ) * (eLpNorm U b μ).toReal ^ θ ∧
    (θ = 0 → q = a) ∧ (θ = 1 → q = b) := by
  obtain ⟨_, _⟩ := fibre 𝕜 (E := E)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Norms.interpolation (θ := 1 - θ)
    ⟨sub_nonneg.mpr hθ.2, sub_le_self 1 hθ.1⟩ (by rwa [sub_sub_cancel])
    hU.aestronglyMeasurable ha hb
  rw [sub_sub_cancel] at h₂
  exact ⟨h₁, h₂, fun he => h₄ (by rw [he, sub_zero]), fun he => h₃ (by rw [he, sub_self])⟩

/-- The set of absolute convergence of a series of fields. -/
def convergence (U : ℕ → X → E) : Set X := {x | ∑' i, ‖U i x‖ₑ < ⊤}

/-- The pointwise sum, set to zero off the set of absolute convergence. -/
def limit (U : ℕ → X → E) : X → E := (convergence U).indicator fun x => ∑' i, U i x

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] in
include 𝕜 in
theorem limit_sum (U : ℕ → X → E) :
    (∀ x ∈ convergence U, HasSum (fun i => U i x) (limit U x)) ∧
    ∀ x ∉ convergence U, limit U x = 0 := by
  obtain ⟨_, _⟩ := fibre 𝕜 (E := E)
  refine ⟨fun x hx => ?_, fun x hx => indicator_of_notMem hx _⟩
  rw [limit, indicator_of_mem hx]
  exact (tsum_enorm_ne_top_iff_summable_norm.mp (ne_of_lt hx)).of_norm.hasSum

omit [FiniteDimensional 𝕜 E] [NormedSpace 𝕜 E] in
theorem sum_bound [SecondCountableTopology E] [SigmaFinite μ] (hq : 1 ≤ q) (hq' : q < ⊤)
    {U : ℕ → X → E} (hU : ∀ i, Measurable (U i)) :
    eLpNorm (fun x => ∑' i, ‖U i x‖ₑ) q μ ≤ ∑' i, eLpNorm (U i) q μ := by
  have hH : Measurable fun z : X × ℕ => U z.2 z.1 := measurable_from_prod_countable_left hU
  have h := Fourier.sectionSize_le (μ := μ) (ν := Measure.count) hq hq'
    (hH.aestronglyMeasurable (μ := μ.prod Measure.count))
  have he : Fourier.sectionSize Measure.count (fun z : X × ℕ => U z.2 z.1) =
      fun x => ∑' i, ‖U i x‖ₑ := funext fun x => lintegral_count _
  rw [he, Fourier.mixedSize, lintegral_count] at h
  refine h.trans_eq (tsum_congr fun i => ?_)
  exact (eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hq).ne' hq'.ne).symm

include 𝕜 in
/-- An absolutely summable series of measurable fields. The sum of the lengths
lies in `L^q` and the partial sums converge in `L^q` to the pointwise sum. -/
theorem series [SigmaFinite μ] (hq : 1 ≤ q) (hq' : q < ⊤) {U : ℕ → X → E}
    (hU : ∀ i, Measurable (U i)) (hs : ∑' i, eLpNorm (U i) q μ < ⊤) :
    MeasurableSet (convergence U) ∧ μ (convergence U)ᶜ = 0 ∧
    eLpNorm (fun x => ∑' i, ‖U i x‖ₑ) q μ ≤ ∑' i, eLpNorm (U i) q μ ∧
    MemLp (fun x => ∑' i, ‖U i x‖) q μ ∧ Measurable (limit U) ∧ MemLp (limit U) q μ ∧
    Tendsto (fun N => eLpNorm (fun x => ∑ i ∈ Finset.range N, U i x - limit U x) q μ)
      atTop (𝓝 0) := by
  obtain ⟨_, _⟩ := fibre 𝕜 (E := E)
  have hm : Measurable fun x => ∑' i, ‖U i x‖ₑ := Measurable.tsum fun i => (hU i).enorm
  have hA : MeasurableSet (convergence U) := measurableSet_lt hm measurable_const
  have hb := sum_bound (μ := μ) hq hq' hU
  have hn : ∀ᵐ x ∂μ, x ∈ convergence U :=
    (summable_norm_of_tsum_eLpNorm_ne_top hq (fun i => (hU i).aestronglyMeasurable) hs.ne).mono
      fun x hx => (tsum_enorm_ne_top_iff_summable_norm.mpr hx).lt_top
  obtain ⟨hl, hz⟩ := limit_sum 𝕜 U
  have hL : Measurable (limit U) := by
    refine measurable_of_tendsto_metrizable (f := fun N => (convergence U).indicator
      fun x => ∑ i ∈ Finset.range N, U i x) (fun N =>
        (Finset.measurable_sum _ fun i _ => hU i).indicator hA) (tendsto_pi_nhds.mpr fun x => ?_)
    by_cases hx : x ∈ convergence U
    · simp only [indicator_of_mem hx]
      exact (hl x hx).tendsto_sum_nat
    · simp only [indicator_of_notMem hx, hz x hx]
      exact tendsto_const_nhds
  have hr (x : X) : ∑' i, ‖U i x‖ = (∑' i, ‖U i x‖ₑ).toReal := by
    by_cases hx : Summable fun i => ‖U i x‖
    · rw [ENNReal.tsum_toReal_eq fun i => enorm_ne_top]
      simp only [toReal_enorm]
    · rw [tsum_eq_zero_of_not_summable hx,
        not_not.mp (mt tsum_enorm_ne_top_iff_summable_norm.mp hx), ENNReal.toReal_top]
  have hS : MemLp (fun x => ∑' i, ‖U i x‖) q μ := by
    refine ⟨((funext hr : (fun x => ∑' i, ‖U i x‖) = _) ▸ hm.ennreal_toReal).aestronglyMeasurable,
      lt_of_le_of_lt (eLpNorm_mono_enorm fun x => ?_) (hb.trans_lt hs)⟩
    rw [hr, enorm_eq_self, Real.enorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have ht (N : ℕ) : eLpNorm (fun x => ∑ i ∈ Finset.range N, U i x - limit U x) q μ ≤
      ∑' i, eLpNorm (U (i + N)) q μ := by
    refine (eLpNorm_mono_enorm_ae (hn.mono fun x hx => ?_)).trans
      (sum_bound hq hq' fun i => hU (i + N))
    have he : ∑ i ∈ Finset.range N, U i x - limit U x = -∑' i, U (i + N) x := by
      rw [← (hl x hx).tsum_eq, ← (hl x hx).summable.sum_add_tsum_nat_add N]
      abel
    rw [he, enorm_neg, enorm_eq_self]
    exact enorm_tsum_le_tsum_enorm
  have hT := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ hs.ne) (fun _ => zero_le) ht
  refine ⟨hA, mem_ae_iff.mp hn, hb, hS, hL, ⟨hL.aestronglyMeasurable, ?_⟩, hT⟩
  refine lt_of_le_of_lt (eLpNorm_mono_enorm fun x => ?_) (hb.trans_lt hs)
  by_cases hx : x ∈ convergence U
  · rw [← (hl x hx).tsum_eq, enorm_eq_self]
    exact enorm_tsum_le_tsum_enorm
  · rw [hz x hx, enorm_zero]
    exact zero_le

omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [MeasurableSpace E]
  [BorelSpace E] [RCLike 𝕜] in
/-- The section essential supremum of a nonnegative measurable function is
measurable, and is zero for the zero measure. -/
theorem essential_supremum [SFinite σ] {F : Y × X → ℝ≥0∞} (hF : Measurable F) :
    (Measurable fun x => essSup (fun y => F (y, x)) σ) ∧
    (σ = 0 → ∀ x, essSup (fun y => F (y, x)) σ = 0) := by
  refine ⟨measurable_of_Ioi fun c => ?_, fun h x => by rw [h, essSup_measure_zero]; rfl⟩
  have h (x : X) : c < essSup (fun y => F (y, x)) σ ↔
      0 < σ ((fun y => (y, x)) ⁻¹' {z | c < F z}) := by
    refine ⟨fun h => pos_iff_ne_zero.mpr fun h₀ => h.not_ge (essSup_le_of_ae_le c ?_),
      fun h => not_le.mp fun hc => h.ne' ?_⟩
    · refine ae_iff.mpr ?_
      simp only [not_le]
      exact h₀
    · have hn := ae_iff.mp ((ENNReal.ae_le_essSup (μ := σ) fun y => F (y, x)).mono
        fun _ hy => hy.trans hc)
      simp only [not_le] at hn
      exact hn
  have hs : (fun x => essSup (fun y => F (y, x)) σ) ⁻¹' Ioi c =
      {x | 0 < σ ((fun y => (y, x)) ⁻¹' {z | c < F z})} := Set.ext h
  rw [hs]
  exact measurableSet_lt measurable_const
    (measurable_measure_prodMk_right (measurableSet_lt measurable_const hF))

end Curvature.AngularCutoff.Integral
