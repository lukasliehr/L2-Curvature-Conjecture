import Curvature.Aggregation.SpectralSum.PhysicalOperators

/-!
# Measures on the slab of the physical datum

For Lemma `st:fd147-1:scalar-annulus`. The measures `dV₀ = dt dμ_t` and `dV = n dV₀` are carried by
the closed slab, so a function which is continuous there is measurable for both. By `1/2 ≤ n ≤ 1`
one has `dV ≤ dV₀ ≤ 2 dV`, and the norms of `L²(dV₀)` cost at most `√2` times those of `L²(dV)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open SpectralSum (closedSlab)
open Optical.PhaseSlab (flatVolume_restrict)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

theorem slab_measurable (S : ℝ) : MeasurableSet (closedSlab S) := measurableSet_Icc.prod .univ

theorem flat_restrict : X.dV₀.restrict (closedSlab S) = X.dV₀ := flatVolume_restrict X.datum.slab

theorem flat_mem : ∀ᵐ x ∂X.dV₀, x.1 ∈ Icc 0 S := by
  have h : ∀ᵐ x ∂X.dV₀.restrict (closedSlab S), x ∈ closedSlab S :=
    ae_restrict_mem (slab_measurable S)
  rw [X.flat_restrict] at h
  exact h.mono fun x hx => hx.1

theorem bulk_ac : X.dV ≪ X.dV₀ := withDensity_absolutelyContinuous _ _

theorem bulk_mem : ∀ᵐ x ∂X.dV, x.1 ∈ Icc 0 S := X.bulk_ac.ae_le X.flat_mem

/-- A function which is continuous on the closed slab is measurable for `dV₀` and for `dV`. -/
theorem slab_aesm {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] {f : ℝ × Space → E} (hf : ContinuousOn f (closedSlab S)) :
    AEStronglyMeasurable f X.dV₀ ∧ AEStronglyMeasurable f X.dV := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have h1 : AEStronglyMeasurable f X.dV₀ := by
    rw [← X.flat_restrict]
    exact (hf.aemeasurable (slab_measurable S)).aestronglyMeasurable
  exact ⟨h1,h1.mono_ac X.bulk_ac⟩

/-- `dV₀ ≤ 2 dV` since `n ≥ 1/2`. -/
theorem flat_le_bulk : X.dV₀ ≤ (2:ℝ≥0∞) • X.dV := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.smul_apply,smul_eq_mul]
  change _ ≤ 2 * (X.dV₀.withDensity fun x => ENNReal.ofReal (X.datum.slab.n x)) s
  rw [withDensity_apply _ hs,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,← setLIntegral_one s]
  refine lintegral_mono_ae (ae_restrict_of_ae (X.flat_mem.mono fun x hx => ?_))
  have h1 := (X.lapse x.1 hx x.2).1
  have h2 : ENNReal.ofReal (2 * X.datum.slab.n x) = 2 * ENNReal.ofReal (X.datum.slab.n x) := by
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  exact (ENNReal.one_le_ofReal.mpr (by linarith)).trans_eq h2

/-- `dV ≤ dV₀` since `n ≤ 1`. -/
theorem bulk_le_flat : X.dV ≤ X.dV₀ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  change (X.dV₀.withDensity fun x => ENNReal.ofReal (X.datum.slab.n x)) s ≤ _
  rw [withDensity_apply _ hs,← setLIntegral_one s]
  refine lintegral_mono_ae (ae_restrict_of_ae (X.flat_mem.mono fun x hx => ?_))
  exact ENNReal.ofReal_le_one.mpr (X.lapse x.1 hx x.2).2

/-- `‖f‖_{L²(dV₀)} ≤ √2 ‖f‖_{L²(dV)}`. -/
theorem flat_norm_le {E : Type*} [NormedAddCommGroup E] (f : ℝ × Space → E) :
    eLpNorm f 2 X.dV₀ ≤ ENNReal.ofReal (√2) * eLpNorm f 2 X.dV := by
  refine (eLpNorm_mono_measure f X.flat_le_bulk).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,smul_eq_mul]
  congr 1
  rw [Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_pos two_pos,ENNReal.ofReal_ofNat]
  norm_num

end Curvature.Aggregation.SignedPrefix
