import Curvature.Hilbert.ManifoldEnergy.Components
import Curvature.Hilbert.EnergyClosure

/-!
# Identifying the differential by local weak tests

For `st:hilbert-a:identification`, restriction to compact subsets of
a chart is enough to pass every test identity. Only the approximants
are differentiated. Local uniqueness of the weak derivatives gives
global uniqueness in the measured bundle.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)
open Sobolev (TendstoLocalL2 HasWeakDeriv axis)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Ortho hg)
    {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)

include hg hχ in
theorem coordinate_bound {K : Set X} (hk : IsCompact K) (hs : K ⊆ χ.target) (i : Fin 3) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ z, ‖component hg U χ i y z‖ ≤ C * ‖z‖ := by
  have hc : ContinuousOn
      (fun y => Real.sqrt (Atlas.coefficients χ g y (axis i) (axis i))) K :=
    ((((hg.chart_metric hχ).smooth.continuousOn.mono hs).clm_apply
      continuousOn_const).clm_apply continuousOn_const).sqrt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨C,fun y hy z => (component_bound hg U χ i y z).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC y hy)) (norm_nonneg _))⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {u : M → ℝ} {b b' : M → X}

include hχ in
theorem local_entries {t : ℕ → tests M}
    (hb : MemLp b 2 (volumeMeasure hg))
    (ht : Tendsto (fun n => eLpNorm (differential hg U (t n) - b) 2 (volumeMeasure hg))
      atTop (𝓝 0)) (i : Fin 3) :
    TendstoLocalL2 ⟨χ.target,χ.open_target⟩
      (fun n => entries hg U χ i (differential hg U (t n))) atTop (entries hg U χ i b) := by
  have hD (n) := (chain_tests hg U).differential (t n)
  have he := chart_localL2 hg hχ le_rfl hD hb ht
  obtain ⟨σ,hσ,hlim⟩ := norm_subsequence (by norm_num : (1:ℝ≥0∞) ≤ 2) hD hb
    ((ENNReal.tendsto_toReal_zero_iff fun n => ((hD n).sub hb).2.ne).mpr ht)
  intro K hK hk
  obtain ⟨C,hC⟩ := coordinate_bound hg U hχ hk hK i
  obtain ⟨hm,hb'⟩ := he K hK hk
  constructor
  · have hs : AEStronglyMeasurable (entries hg U χ i b) (volume.restrict K) := by
      have ha (n : ℕ) := ((weak_test hg U hχ (t (σ n)) i).target).integrableOn_compact_subset hK hk
      apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (ha n).aestronglyMeasurable)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (ae_chart hg hχ hlim)] with y hy
      exact ((component_continuous hg U χ i y).tendsto _).comp hy
    exact hm.of_le_mul (c := C) hs ((ae_restrict_mem hk.measurableSet).mono
      fun _ hy => hC _ hy _)
  · have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hb' (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _)
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    simp only [Pi.sub_apply,entries,← component_sub,Function.comp_apply]
    exact hC _ hy _

/-- Validity for an arbitrary chosen representative of each class. -/
theorem weak (h : EnergyGraph (volumeMeasure hg) (tests M) (differential hg U) u b)
    {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) (i : Fin 3) :
    HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis i] (u ∘ χ.symm) (entries hg U χ i b) := by
  obtain ⟨t,ht,hd⟩ := h.approx
  have hf := chart_localL2 hg hχ (by norm_num : (2:ℝ≥0∞) ≤ 6)
    (fun n => (chain_tests hg U).value (t n)) h.value ht
  exact HasWeakDeriv.closed (fun n => weak_test hg U hχ (t n) i) hf
    (local_entries hg U hχ h.differential hd i)

theorem unique (h : EnergyGraph (volumeMeasure hg) (tests M) (differential hg U) u b)
    (h' : EnergyGraph (volumeMeasure hg) (tests M) (differential hg U) u b') :
    b =ᵐ[volumeMeasure hg] b' := by
  apply ae_of_charts hg
  intro χ hχ
  have he (i) := (weak hg U h hχ i).unique (weak hg U h' hχ i)
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet,ae_all_iff.mpr he] with y hy hy'
  exact component_ext hg U hχ hy hy'

end Curvature.Hilbert.ManifoldEnergy
