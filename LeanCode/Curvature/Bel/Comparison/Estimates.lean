import Curvature.Bel.Balance
import Curvature.Bel.CurvatureFlux
import Curvature.Bel.VacuumCurrent.Positivity
import Curvature.Bel.Comparison.Reduction

/-!
# The signed time and optical comparison estimates

Lemma 19.49 (`st:bel:comparison-cuts:balance`), parts (1) and (2).
The lower time may be earlier than every point in the comparison
region, equal to the cap, or later. Each optical term is the integral
of the ordered squared observer norm with factor one quarter.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Comparison

variable {R : Region} {D : Set ChartPoint}

theorem integrable (R : Region) :
    Integrable (fun p => R.P p (R.T₀ p)) R.initialMeasure ∧
    ∀ K ⊆ R.omega, IsCompact K →
      IntegrableOn (R.Divergence (R.current R.P)) K R.volumeMeasure ∧
      (∀ t, IntegrableOn (fun p => R.P p (R.T p)) (K ∩ R.leaf t) (R.leafMeasure t)) ∧
      (∀ (Q : Phase R) v,
        IntegrableOn (R.insertNormSq Q.L) (K ∩ Q.level v) (Q.measure v)) := by
  obtain ⟨hi,h⟩ := balance_integrable R.smooth_P
  refine ⟨hi,fun K hs hk => ?_⟩
  obtain ⟨hb,he,_⟩ := h K hs hk
  exact ⟨hb,he,fun Q v => (Q.curvature_flux v hk hs).2.1⟩

theorem initial_nonneg (R : Region) : 0 ≤ R.initialEnergy :=
  setIntegral_nonneg R.initial_compact.measurableSet
    (fun p hp => R.P_nonneg p hp.1.1 _ (GraphInput.graph_causal hp))

theorem energy_nonneg (hk : IsCompact D) (hs : D ⊆ R.omega) (t : ℝ) :
    0 ≤ R.energy D t :=
  setIntegral_nonneg (R.compact_leaf t hk (hs.trans R.toShape.omega_subset)).measurableSet
    (fun p hp => R.P_nonneg p hp.2.1 _ (R.future_normal hp.2.1))

theorem flux_nonneg (Q : Phase R) (v : ℝ) (hk : IsCompact D) (hs : D ⊆ R.omega) :
    0 ≤ Q.flux v D := by
  rw [Phase.flux,← (Q.curvature_flux v hk hs).2.2]
  exact setIntegral_nonneg (Q.compact_level v hk (hs.trans R.toShape.omega_subset)).measurableSet
    (fun p hp => R.P_nonneg p hp.2.1 _ (Q.future hp.2.1))

theorem signed (c : Restrictions R) : SignedBound c := by
  have H := balance c R.smooth_P R.P_nonneg
  have he (o : c.Opt) :
      (∫ p in c.D ∩ o.val.1.level o.val.2,
        R.P p (o.val.1.L p) ∂o.val.1.measure o.val.2) = o.val.1.flux o.val.2 c.D :=
    (o.val.1.curvature_flux o.val.2 c.compact c.subset).2.2
  simp_rw [he] at H
  exact H

theorem time_balance (R : Region) (t : ℝ) (ht : t ≤ R.final) :
    R.energy (untilTime R t) t ≤ R.initialEnergy + R.bulk (untilTime R t) ∧
    R.initialEnergy + R.bulk (untilTime R t) ≤ R.initialEnergy + |R.bulk (untilTime R t)| :=
  time_of_signed ht (signed _)

theorem late_balance (R : Region) (t : ℝ) (ht : R.final < t) :
    R.energy R.omega t = 0 ∧ R.energy R.omega t ≤ R.initialEnergy + |R.bulk R.omega| := by
  rw [R.energy_after ht]
  exact ⟨rfl,add_nonneg (initial_nonneg R) (abs_nonneg _)⟩

theorem optical_balance (Q : Phase R) (v : ℝ) :
    Q.flux v (optical Q v) + R.energy (optical Q v) R.final ≤
      R.initialEnergy + R.bulk (optical Q v) :=
  optical_of_signed Q v (signed _)

theorem plus_balance (Q : Phase R) (v s : ℝ) :
    Q.flux v (plus Q v s) + R.energy (plus Q v s) R.final ≤
      R.initialEnergy + R.energy (plus Q v s) s + R.bulk (plus Q v s) :=
  plus_of_signed Q v s (signed _)

theorem minus_balance (Q : Phase R) (v s : ℝ) :
    Q.flux v (minus Q v s) + R.energy (minus Q v s) (min s R.final) ≤
      R.initialEnergy + R.bulk (minus Q v s) :=
  minus_of_signed Q v s (signed _)

theorem minus_balance_at (Q : Phase R) (v s : ℝ) (hs : s ≤ R.final) :
    Q.flux v (minus Q v s) + R.energy (minus Q v s) s ≤
      R.initialEnergy + R.bulk (minus Q v s) := by
  simpa only [min_eq_left hs] using minus_balance Q v s

theorem optical_absolute (Q : Phase R) (v s : ℝ) :
    Q.flux v (optical Q v) + R.energy (optical Q v) R.final ≤
      R.initialEnergy + |R.bulk (optical Q v)| ∧
    Q.flux v (plus Q v s) + R.energy (plus Q v s) R.final ≤
      R.initialEnergy + R.energy (plus Q v s) s + |R.bulk (plus Q v s)| ∧
    Q.flux v (minus Q v s) + R.energy (minus Q v s) (min s R.final) ≤
      R.initialEnergy + |R.bulk (minus Q v s)| :=
  ⟨absolute_bulk (optical_balance Q v), absolute_bulk (plus_balance Q v s),
    absolute_bulk (minus_balance Q v s)⟩

/-- The two estimates on full traces used for the regional argument. -/
theorem full_time_trace (R : Region) (t : ℝ) :
    R.energy R.omega t ≤ R.initialEnergy + |R.bulk (untilTime R t)| := by
  rcases le_or_gt t R.final with ht|ht
  · rw [← R.energy_trace t]
    exact (time_balance R t ht).1.trans (time_balance R t ht).2
  · rw [R.energy_after ht]
    exact add_nonneg (initial_nonneg R) (abs_nonneg _)

theorem full_optical_trace (Q : Phase R) (v : ℝ) :
    Q.flux v R.omega ≤ R.initialEnergy + |R.bulk (optical Q v)| := by
  rw [← Q.flux_trace v]
  exact (le_add_of_nonneg_right
    (energy_nonneg (optical_compact Q v) inter_subset_left R.final)).trans
      (absolute_bulk (optical_balance Q v))

end Comparison
end Curvature.Bel
