import Curvature.ClassicalLapse.Family

/-!
# The actual suprema of a normal-flow family

Definition 136.2 uses the least upper bounds from (F5). They are
finite extended nonnegative numbers before conversion to real
numbers. No bound here requires attainment.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
namespace Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)

def K : ℝ :=
  (⨆ t : Icc a b, ⨆ p, ENNReal.ofReal
    ((F.metric t.val t.property).tensorNorm (Tensor.ofFormField (F.k t.val) p))).toReal

def packet (t : ℝ) (ht : t ∈ Icc a b) (j : ℕ) :=
  packetAt (F.metric t ht) (F.k_regular t ht) j

def Q (j : ℕ) : ℝ :=
  (⨆ t : Icc a b, F.packet t.val t.property j).toReal

def C := Real.exp (2*(b-a)*F.K)

def S := F.S₀ * √F.C

theorem K_nonneg : 0 ≤ F.K := ENNReal.toReal_nonneg
theorem Q_nonneg (j : ℕ) : 0 ≤ F.Q j := ENNReal.toReal_nonneg
theorem S_nonneg : 0 ≤ F.S := mul_nonneg F.sobolev.1 (Real.sqrt_nonneg _)

theorem K_eq : ENNReal.ofReal F.K = ⨆ t : Icc a b, ⨆ p, ENNReal.ofReal
    ((F.metric t.val t.property).tensorNorm (Tensor.ofFormField (F.k t.val) p)) :=
  ENNReal.ofReal_toReal F.k_finite.ne

theorem Q_eq (j : ℕ) :
    ENNReal.ofReal (F.Q j) = ⨆ t : Icc a b, F.packet t.val t.property j :=
  ENNReal.ofReal_toReal (F.packet_finite j).ne

theorem k_bound (t : ℝ) (ht : t ∈ Icc a b) (p : M) :
    (F.metric t ht).tensorNorm (Tensor.ofFormField (F.k t) p) ≤ F.K := by
  apply (ENNReal.ofReal_le_ofReal_iff F.K_nonneg).mp
  rw [F.K_eq]
  exact le_iSup_of_le (⟨t,ht⟩ : Icc a b) (le_iSup_of_le p le_rfl)

theorem packet_le (t : ℝ) (ht : t ∈ Icc a b) (j : ℕ) :
    F.packet t ht j ≤ ENNReal.ofReal (F.Q j) := by
  rw [F.Q_eq]
  exact le_iSup_of_le (⟨t,ht⟩ : Icc a b) le_rfl

theorem Q_mono : Monotone F.Q := by
  intro i j hij
  apply (ENNReal.ofReal_le_ofReal_iff (F.Q_nonneg j)).mp
  rw [F.Q_eq,F.Q_eq]
  refine iSup_mono fun t => add_le_add le_rfl ?_
  exact (F.metric t.val t.property).intrinsicSize_mono
    (F.k_regular t.val t.property).coarea hij

def u (t : ℝ) (p : M) := 1 - F.n t p

def V (t : ℝ) (ht : t ∈ Icc a b) := Initial.normSq (F.metric t ht) (F.k t)

def B (t : ℝ) (p : M) := (F.g t p).inverse

end Family
end Curvature.ClassicalLapse
