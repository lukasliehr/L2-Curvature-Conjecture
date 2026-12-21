import Curvature.Hilbert.NFIntrinsic
import Curvature.Hilbert.CovariantProducts
import Curvature.Hilbert.NFLapse.Budget
import Curvature.Hilbert.NFLapse.Energy
import Curvature.Hilbert.NFLapse.Constants

/-!
# Covariant derivatives of the spatial lapse potential

In the two-factor contraction `V = |k|²`, one factor is bounded
pointwise and one is in L². The same subset expansion gives the
pointwise estimate by bounding both factors.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert
open Tensor (Field RegularOn covariantDerivative)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)
local notation "μ" => volumeMeasure (F.metric t ht)

open Commuted (jet)
set_option maxHeartbeats 500000

def kLength (i : ℕ) (x : M) := (F.metric t ht).tensorNorm (F.kJet t ht i x)
def VLength (i : ℕ) (x : M) := (F.metric t ht).tensorNorm (jet (F.metric t ht) (F.V t ht) i x)

theorem V_expansion (i : ℕ) (x : M) :
    F.VLength t ht i x ≤ ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
      (F.kLength t ht l x * F.kLength t ht (i-l) x) := by
  unfold VLength
  rw [← Commuted.norm_covJets_scalar (F.metric t ht) (F.V_smooth t ht)]
  exact CovariantProducts.square_bound (F.metric t ht) (F.k_regular t ht) i x
    (Tensor.smooth_scalar Initial.basis isOpen_univ (F.V_smooth t ht).contMDiffOn)

private theorem choose_sum (i : ℕ) :
    (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ)) = 2^i := by
  exact_mod_cast Nat.sum_range_choose i

variable {i j : ℕ}

theorem point_k (hi : i < j) (x : M) :
    F.kLength t ht i x ≤ point F.S (F.Q j) :=
  (F.k_point t ht i x).trans (mul_le_mul_of_nonneg_left (F.Q_mono hi) F.pointCost_nonneg)

theorem budget_k (hi : i < j) : Budget μ (F.kLength t ht i) (F.Q j) :=
  ⟨F.Q_nonneg j, continuousOn_univ.mp ((F.metric t ht).tensorNorm_regularOn (F.kJet_regular t ht i)),
    (F.k_two t ht i).trans (ENNReal.ofReal_le_ofReal (F.Q_mono (by omega)))⟩

theorem V_point (hi : i < j) (x : M) :
    F.VLength t ht i x ≤ 2^i * point F.S (F.Q j)^2 := by
  rw [← choose_sum,Finset.sum_mul]
  refine (F.V_expansion t ht i x).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [Finset.mem_range] at hl
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (F.point_k t ht (by omega : l < j) x)
    (F.point_k t ht (by omega : i-l < j) x) (Real.sqrt_nonneg _)
      (point_nonneg F.S_nonneg (F.Q_nonneg _))) (by positivity)

theorem V_two (hi : i < j) :
    (F.metric t ht).tensorL2 (jet (F.metric t ht) (F.V t ht) i) ≤
      ENNReal.ofReal (2^i * F.Q j * point F.S (F.Q j)) := by
  let P := point F.S (F.Q j)
  have hp : 0 ≤ P := point_nonneg F.S_nonneg (F.Q_nonneg _)
  have h : Budget μ (fun x => ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
      (P * F.kLength t ht (i-l) x))
      (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) * (P * F.Q j)) :=
    Budget.sum _ (f := fun l x => (i.choose l : ℝ) * (P * F.kLength t ht (i-l) x))
      (A := fun l => (i.choose l : ℝ) * (P * F.Q j)) (fun l _ =>
        ((F.budget_k t ht (by omega : i-l < j)).scale hp).scale (by positivity))
  rw [← Finset.sum_mul,choose_sum,mul_comm P,← mul_assoc] at h
  refine h.dominate (f := F.VLength t ht i) (fun _ => Real.sqrt_nonneg _) (fun x =>
    (F.V_expansion t ht i x).trans (Finset.sum_le_sum fun l hl => ?_))
  rw [Finset.mem_range] at hl
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (F.point_k t ht (by omega : l < j) x) (Real.sqrt_nonneg _))
    (by positivity)

theorem V_budget (hi : i < j) :
    Budget μ (F.VLength t ht i) (2^i * F.Q j * point F.S (F.Q j)) := by
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (F.Q_nonneg _))
    (point_nonneg F.S_nonneg (F.Q_nonneg _)),?_,F.V_two t ht hi⟩
  exact continuousOn_univ.mp ((F.metric t ht).tensorNorm_regularOn
    (Commuted.jet_regular (F.metric t ht) (F.V_smooth t ht) i))

end Family
end Curvature.ClassicalLapse
