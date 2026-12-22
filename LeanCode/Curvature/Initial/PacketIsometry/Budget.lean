import Curvature.Initial.PacketIsometry.Control
import Curvature.Initial.PacketIsometry.Defect
import Curvature.Initial.BandIsometry

/-!
# Uniform window and size for the near-isometry

The finite-band error has a linear coefficient fixed by the partition,
the original separation and the synthesis bounds. Choose the dyadic
window from the long-range estimate before choosing the size threshold.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketIsometry
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P4 P6 P8 Symbol)
open GlobalGram (Operator Agrees)
open Optical.NormalData (plus)
open WordDerivatives (amplitude)
open Differentiate (normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K A R : ℝ} {D : Input P ε} {N : Partitions} {L : ℕ}

open ScalarAssembly (nearCost bandCost bandRho CK)

def large (P : Parameters) (N : Partitions) (L : ℕ) (K A : ℝ) :=
  bandCost N L P.scalar 1 2 K A (oppositeCost N K)

def compact (P : Parameters) (N : Partitions) (L : ℕ) :=
  hsCost P * (2 * N.cutoff L)^((5:ℝ)/2)

def rate (P : Parameters) (N : Partitions) (L : ℕ) (K A : ℝ) :=
  1 + large P N L K A + 3 * compact P N L

theorem compact_nonneg (P : Parameters) (N : Partitions) (L : ℕ) :
    0 ≤ compact P N L := by
  have hh := N.cutoff_ge_one L
  have hu := hs_nonneg P
  unfold compact
  positivity

theorem large_le (P : Parameters) (N : Partitions) (L : ℕ) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    oppositeCost N K ≤ large P N L K A := by
  have hn := ScalarAssembly.nearCost_nonneg N L P.scalar (ε := 1) zero_le_one
    (by norm_num : (2:ℝ) ≤ 2) (zero_le_one.trans hK)
  unfold large bandCost
  refine le_add_of_nonneg_left ?_
  unfold CK
  positivity

theorem rate_pos (P : Parameters) (N : Partitions) (L : ℕ) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    0 < rate P N L K A := by
  have hl := (opposite_nonneg N hK).trans (large_le P N L hK hA)
  have hc := compact_nonneg P N L
  unfold rate
  positivity

theorem rate_bounds (P : Parameters) (N : Partitions) (L : ℕ) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    oppositeCost N K ≤ rate P N L K A ∧ compact P N L ≤ rate P N L K A ∧
      ∀ ε : ℝ, 0 ≤ ε →
      bandRho N L P.scalar ε 2 K (A*ε) (oppositeCost N K * ε) (hsCost P) ≤
        rate P N L K A * ε := by
  have ho := large_le P N L hK hA
  have hl := (opposite_nonneg N hK).trans ho
  have hc := compact_nonneg P N L
  have hu : large P N L K A ≤ rate P N L K A := by unfold rate; linarith
  have ht : 3 * compact P N L ≤ rate P N L K A := by unfold rate; linarith
  refine ⟨ho.trans hu,le_trans (by linarith) ht,fun e he => max_le ?_ ?_⟩
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hu he)
    unfold large bandCost nearCost
    ring
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right ht he)
  unfold compact
  ring

theorem window (R : ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ 24 * R * ((2:ℝ)^J)⁻¹ ≤ 1/8 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (192*R) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1,by omega,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have he : (2:ℝ)^n ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

def threshold (J : ℕ) (Q : ℝ) := (8 * (12 * (J:ℝ) + 1) * Q)⁻¹

theorem threshold_pos (J : ℕ) {Q : ℝ} (hQ : 0 < Q) : 0 < threshold J Q := by
  unfold threshold
  positivity

theorem small {J : ℕ} {Q : ℝ} (hQ : 0 < Q) (hε : 0 ≤ ε) (hs : ε ≤ threshold J Q) :
    Q * ε ≤ 1 ∧ (12 * (J:ℝ) + 1) * (Q * ε) ≤ 1/8 := by
  have ht : (8 * (12 * (J:ℝ) + 1) * Q) * ε ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    exact mul_inv_cancel₀ (by positivity)
  have he : (12 * (J:ℝ) + 1) * (Q * ε) ≤ 1/8 := by linarith only [ht]
  exact ⟨(le_mul_of_one_le_left (mul_nonneg hQ.le hε)
    (by have := Nat.cast_nonneg (α := ℝ) J; linarith : 1 ≤ 12 * (J:ℝ) + 1)).trans
      (he.trans (by norm_num)),he⟩

end Curvature.Initial.PacketIsometry
