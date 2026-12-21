import Curvature.Einstein.Filled.Packet
import Curvature.Einstein.Filled.Estimates

/-!
# A single packet with the preselected bounds

All jet bounds use the same reduced solution. The energy estimate
and the higher norms refer to the identical time slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled

open EndWaves.Transfer (Window Bound stateRow metricRow)
open Iteration (Domain size pathSize Curve Uniform openSlab metricField timeJet)
open Reduction (State E decode)
open CanonicalSlab (initial initialMetric initialVelocity strictRegion)

variable {T t Λ L M B₂ A P : ℝ} {C : ℕ → ℕ → ℝ} {B D : ℕ → ℝ}
    {h k : ConstraintFields.Field} {G : Iteration.Field E} {U : Iteration.Field State}

namespace Half

variable (hT : 0 < T) (hu : Uniform Λ T L C (initialMetric h) (initialVelocity h k) G U)
    (d : Data Λ M B h k) (hd : Costs Λ D) (he : B 2 = B₂) (hC : ∀ j m, 0 < C j m)
local notation "I" => Icc (-(T/2)) (T/2)
include hT hu d hd he hC

theorem upper (j m : ℕ) (s : ℝ) (hs : s ∈ I) :
    size m (timeJet (T/2) j U s) ≤ rates D C B₂ B j m := by
  have hc := (hu.smooth _ (half hT)).timeJet_curve (half hT).1 j
  have hm := (hc.size_le_pathSize isCompact_Icc m hs).trans (hu.high _ (half hT) j m)
  exact hm.trans (mul_le_mul_of_nonneg_left
    (d.estimate hd he (le_max_left 2 (m+j))).2 (hC j m).le)

theorem high (i : ℕ) (hi : 1 ≤ i) (j : ℝ) (hj : 0 ≤ j) :
    Ordered.RealBound i j hj I (metricField G) (highCost D C B₂ i j (B (required i j))) := by
  rw [← rates_high]
  exact ordered_jets (half hT).1 (Iteration.isOpen_openSlab T) hu.solves.smooth (point_mem hT)
    (state_eq hT hu) (hu.smooth _ (half hT)) (rates D C B₂ B) (upper hT hu d hd he hC) hi hj

theorem packet (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hs : T ≤ 1) (hm : InitialControl h k (A * N h k))
    (hP : 1 ≤ P) (hE : Low.Energy Λ L P)
    (hdata : HasData (openSlab T) (metricField G) (CanonicalData.g₀ h) (CanonicalData.g₁ h k))
    (hv : ∀ O : Set Domain, IsOpen O → ConstraintFields.Vacuum O h k →
      ∀ x ∈ strictRegion T (cW hΛ) O, Chart.ricci (metric (metricField G)) x = 0 ∧
        ∀ i, scalarWave (metricField G) (coordinate i) x = 0) :
    Packet hΛ (T/2) (Low.totalFactor Λ L P * (1+C 0 2) * A * N h k)
      (fun i j => highCost D C B₂ i j (B (required i j))) h k (metricField G) := by
  have ht := table hT hu hΛ hL hs (hC 0 2).le hm hE hP
  rw [show Low.totalFactor Λ L P * ((1+C 0 2)*(A*N h k)) =
    Low.totalFactor Λ L P * (1+C 0 2) * A * N h k by ring] at ht
  have hh : 2 * (T/2) = T := by ring
  refine ⟨?_,?_,?_,?_,?_,ht,high hT hu d hd he hC⟩
  · rw [hh]; exact hu.solves
  · rw [hh]; exact hu.values
  · rw [hh]; exact hu.reduced
  · rw [hh]; exact hdata
  · rw [hh]; exact hv

end Half
end Curvature.Einstein.Filled
