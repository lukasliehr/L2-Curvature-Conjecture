import Curvature.Initial.ScalarRows.Kernel
import Curvature.Initial.ScalarPackets.Packing

/-!
# Separated row bound on the angular lattice

Lemma 63.7, `st:scalar-assembly:row-sums`. A positive separation
puts each center in one of the rings indexed from 1 to ⌊2/h⌋.
The center of the row need not belong to the lattice.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


namespace Fine

variable {C Λ : ℝ} {hΛ : 1 ≤ Λ} (Q : Fine C (width hΛ))
open Kernel (power)

theorem sum_ring (ν : Sphere) (r : ℕ) (hr : 1 ≤ r) (s : Finset ↥Q.Z)
    (hs : ∀ i ∈ s, (r:ℝ) * (width hΛ).val ≤ dist ν i.val ∧
      dist ν i.val < ((r:ℝ) + 1) * (width hΛ).val) :
    ∑ i ∈ s, K₁ Λ (dist ν i.val) ≤ 32 * (power r + (width hΛ).val) := by
  have hc : s.card ≤ 16 * (1+r) :=
    (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hs i hi⟩)).trans (Q.ring_count ν r)
  have hc' : (s.card:ℝ) ≤ (r:ℝ) * 32 := by
    exact_mod_cast (show s.card ≤ r * 32 by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ hr'
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => Kernel.ring_le hΛ hr' (hs i hi).1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  have hp := (width hΛ).property.1
  exact mul_le_mul_of_nonneg_right hc' (by unfold power; positivity)

theorem sum_separated (ν : Sphere) {L : ℕ} (hL : 1 ≤ L) :
    ∑ i : Q.Z with L * (width hΛ).val < dist ν i.val, K₁ Λ (dist ν i.val) ≤ CK := by
  let h := (width hΛ).val
  have hp : 0 < h := (width hΛ).property.1
  let s := (Finset.univ : Finset ↥Q.Z).filter fun i => L * h < dist ν i.val
  let idx (i : Q.Z) := ⌊dist ν i.val / h⌋₊ - 1
  have hi (i : Q.Z) (hi : i ∈ s) : 1 ≤ ⌊dist ν i.val / h⌋₊ := by
    refine hL.trans (Nat.le_floor ?_)
    exact (le_div_iff₀ hp).mpr (Finset.mem_filter.mp hi).2.le
  have hm : ∀ i ∈ s, idx i ∈ Finset.range ⌊2/h⌋₊ := by
    intro i hi'
    have hc := Nat.floor_mono (div_le_div_of_nonneg_right (CapArea.dist_le i.val ν) hp.le)
    have := hi i hi'
    rw [Finset.mem_range]
    unfold idx
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.sum_le_sum ?_).trans (Kernel.radial_sum (width hΛ))
  intro j _
  rw [← Nat.cast_succ]
  apply Q.sum_ring ν (j+1) (Nat.succ_pos j)
  intro i hi'
  obtain ⟨hm',hj⟩ := Finset.mem_filter.mp hi'
  have he : j+1 = ⌊dist ν i.val / h⌋₊ := by
    rw [← hj]
    exact Nat.sub_add_cancel (hi i hm')
  rw [he]
  exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

end Fine

end Curvature.Initial.ScalarAssembly
