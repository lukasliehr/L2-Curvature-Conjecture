import Curvature.ClassicalLapse.Family
import Curvature.Green.Capacity.Sobolev
import Curvature.Green.CompactCaps

/-!
# Input on one prescribed initial end

The comparison and all derivative sums are given on the full
exterior in the original coordinates. The chart system records
the actual dilation and extensions of each finite chart.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix)
open Extension.Classical (entries MemW MatArray)
open Green (Comparison)
open Sobolev (classicalGradient)
open Weighted (exterior)
local notation "I" => 𝓘(ℝ,X)
variable {D : MaximalData}

def chartArray {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (χ : OpenPartialHomeomorph M X) (k : BilinearField I M) (x : X) : MatArray :=
  entries.symm (metricMatrix χ k x)

structure EndData (D : MaximalData) where
  R : ℝ
  Λ : ℝ
  radius : 1 ≤ R
  Φ : OpenPartialHomeomorph D.M X
  atlas : Φ ∈ maximalAtlas I ∞ D.M
  compact : IsCompact Φ.sourceᶜ
  target : Φ.target = (exterior R : Set X)
  comparison : Comparison D.g Φ Φ.source Λ
  initial_g : ∀ q, MemW (exterior R) q 2 (classicalGradient (chartArray Φ D.g))
  initial_k : ∀ q, MemW (exterior R) q 2 (chartArray Φ D.k)

structure InitialCharts (H : EndData D) where
  N : ℕ
  A : Atlas D.M N
  c : ℝ
  one : 1 ≤ c
  comparison : ∀ i, Comparison D.g (A.chart i) (A.chart i).source c
  initial_g : ∀ q, InH q (A.first D.g)
  initial_k : ∀ q, InH q (A.form D.k)
  S₀ : ℝ
  sobolev : Hilbert.ManifoldEnergy.SobolevBound D.metric S₀
  end_source : (A.chart 0).source = H.Φ.source
  end_eq : ∀ p ∈ H.Φ.source, A.chart 0 p = H.R⁻¹ • H.Φ p
  extension : ∀ i : Fin N, IsCompact (closure (A.chart i.succ).source) ∧
    ∃ χ ∈ maximalAtlas I ∞ D.M, closure (A.chart i.succ).source ⊆ χ.source ∧
      EqOn (A.chart i.succ) χ (A.chart i.succ).source

namespace EndData
variable (H : EndData D)

theorem one : 1 ≤ H.Λ := H.comparison.one
theorem pos : 0 < H.R := zero_lt_one.trans_le H.radius

theorem caps {s : ℝ} (hs : H.R < s) :
    (Green.endCap H.Φ s).Nonempty ∧ IsCompact (Green.endCap H.Φ s) ∧
      IsClosed (Green.closedTail H.Φ s) ∧ ¬ CompactSpace D.M := by
  have hc := H.comparison.bound
  rw [H.Φ.image_source_eq_target] at hc
  exact Green.compact_caps D.metric H.atlas H.target H.pos hs H.one
    (fun y hy v => (hc y hy v).2) le_rfl (fun y hy v => (hc y (H.target.symm.le hy) v).1)
    H.compact D.complete

include H in
theorem noncompact : NoncompactSpace D.M :=
  ⟨fun h => (H.caps (lt_add_one _)).2.2.2 ⟨h⟩⟩

def ends : Green.AEEnds D.metric 1 H.R H.Λ where
  count := le_rfl
  radius := H.pos
  one := H.one
  chart _ := H.Φ
  atlas _ := H.atlas
  target _ := H.target
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  compact s hs := by
    simpa only [Green.endCore,Green.endCap,iUnion_const] using (show IsCompact (Green.endCap H.Φ s) from
      (H.caps hs).2.1)
  comparison _ := H.comparison

end EndData
end Curvature.ClassicalLapse
