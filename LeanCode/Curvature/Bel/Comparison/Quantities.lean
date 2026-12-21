import Curvature.Bel.VacuumCurrent.Basic
import Curvature.Bel.Balance.Finiteness
import Curvature.Bel.Comparison.Cuts

/-!
# Curvature integrals on closed subsets

Lemma 19.49 (`st:bel:comparison-cuts:balance`). The graph integral uses
the original graph normal. The spacelike cut uses the coordinate time
normal. Optical flux inserts the null field into the last curvature
slot before taking the squared observer norm.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
variable (R : Region)

def initialEnergy := ∫ p in R.initial, R.P p (R.T₀ p) ∂R.initialMeasure

def energy (D : Set ChartPoint) (t : ℝ) :=
  ∫ p in D ∩ R.leaf t, R.P p (R.T p) ∂R.leafMeasure t

def bulk (D : Set ChartPoint) :=
  ∫ p in D, R.Divergence (R.current R.P) p ∂R.volumeMeasure

theorem initial_empty (he : R.initial = ∅) : R.initialEnergy = 0 := by
  simp [initialEnergy,he]

theorem energy_empty {D : Set ChartPoint} {t : ℝ} (he : D ∩ R.leaf t = ∅) :
    R.energy D t = 0 := by simp [energy,he]

theorem bulk_empty : R.bulk ∅ = 0 := by simp [bulk]

theorem energy_after {t : ℝ} (ht : R.final < t) : R.energy R.omega t = 0 :=
  R.energy_empty (Comparison.late_empty R ht)

theorem energy_trace (t : ℝ) :
    R.energy (Comparison.untilTime R t) t = R.energy R.omega t := by
  rw [energy,energy,Comparison.time_trace]

end Region

namespace Phase
variable {R : Region} (Q : Phase R)

def flux (v : ℝ) (D : Set ChartPoint) :=
  1/4 * ∫ p in D ∩ Q.level v, R.insertNormSq Q.L p ∂Q.measure v

theorem flux_empty {v : ℝ} {D : Set ChartPoint} (he : D ∩ Q.level v = ∅) :
    Q.flux v D = 0 := by simp [flux,he]

theorem flux_trace (v : ℝ) :
    Q.flux v (Comparison.optical Q v) = Q.flux v R.omega := by
  rw [flux,flux,Comparison.optical_trace]

end Phase
end Curvature.Bel
