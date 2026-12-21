import Curvature.Bel.Balance.Bulk
import Curvature.Bel.Phase.Measure
import Curvature.Bel.OtherTraces.Leaf

/-!
# Compact integrability of the comparison terms

Lemma 19.45 (`st:fd021-1:comparison-balance`). State the finiteness
assertions on arbitrary compact portions, including ones unrelated
to any particular choice of the optional restrictions.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {K : Set ChartPoint}

theorem Region.leaf_integrable (R : Region) (hP : ChartSmooth R.O P)
    (t : ℝ) (hk : IsCompact K) (hs : K ⊆ R.leaf t) :
    IntegrableOn (fun p => P p (R.T p)) K (R.leafMeasure t) :=
  integrable_compact_of_measure hk (R.leaf_measure_finite t hk hs)
    (((hP.smoothOn.continuousOn).clm_apply R.smoothT.smoothOn.continuousOn).mono
      (fun _ hx => (hs hx).1))

theorem Phase.optical_integrable (Q : Phase R) (hP : ChartSmooth R.O P)
    (v : ℝ) (hk : IsCompact K) (hs : K ⊆ Q.level v) :
    IntegrableOn (fun p => P p (Q.L p)) K (Q.measure v) :=
  integrable_compact_of_measure hk (Q.compact_finite v hk hs)
    (((hP.smoothOn.continuousOn).clm_apply Q.smoothL.smoothOn.continuousOn).mono
      (fun _ hx => (hs hx).1))

theorem Region.compact_leaf (R : Region) (t : ℝ) (hk : IsCompact K) (hs : K ⊆ R.O) :
    IsCompact (K ∩ R.leaf t) := by
  have he : K ∩ R.leaf t = K ∩ {p | p.1 = t} := by
    ext p
    exact and_congr_right (fun h => and_iff_right (hs h))
  rw [he]
  exact hk.inter_right (isClosed_eq continuous_fst continuous_const)

/-- These four integrabilities apply without any positivity assumption
on the covector. In particular every term in the signed balance is finite. -/
theorem balance_integrable (hP : ChartSmooth R.O P) :
    Integrable (fun p => P p (R.T₀ p)) R.initialMeasure ∧
    ∀ K ⊆ R.omega, IsCompact K →
      IntegrableOn (R.Divergence (R.current P)) K R.volumeMeasure ∧
      (∀ t, IntegrableOn (fun p => P p (R.T p)) (K ∩ R.leaf t) (R.leafMeasure t)) ∧
      (∀ (Q : Phase R) v, IntegrableOn (fun p => P p (Q.L p)) (K ∩ Q.level v) (Q.measure v)) :=
  ⟨R.initial_integrable hP, fun _ hs hk =>
    ⟨R.bulk_integrable hP hk hs,
      fun t => R.leaf_integrable hP t
        (R.compact_leaf t hk (hs.trans R.toShape.omega_subset)) inter_subset_right,
      fun Q v => Q.optical_integrable hP v
        (Q.compact_level v hk (hs.trans R.toShape.omega_subset)) inter_subset_right⟩⟩

end Curvature.Bel
