import Curvature.Initial.ScalarPackets.Tests

/-!
# Summing the radial majorant for the separated kernel

For `st:scalar-assembly:row-sums`, an annulus of index r has
at most 32r centers. After removing that factor, the two terms
cost r^(-3/2) and the angular width, respectively.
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


def CK : ℝ := 160

theorem CK_pos : 0 < CK := by norm_num [CK]

namespace Kernel

def power (r : ℝ) : ℝ := (r * √r)⁻¹

theorem power_le {r : ℝ} (hr : 0 < r) :
    power (r + 1) ≤ 2 / √r - 2 / √(r + 1) := by
  let x := √(r+1)
  let y := √r
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : y ≤ x := Real.sqrt_le_sqrt (by linarith)
  have he : x ^ 2 = r + 1 := Real.sq_sqrt (by positivity)
  have hy' : y ^ 2 = r := Real.sq_sqrt hr.le
  have hh : (x-y) * (x+y) = 1 := by nlinarith
  have hu : y * (x+y) ≤ 2 * (r+1) := by nlinarith [mul_le_mul_of_nonneg_right hxy hx.le]
  have hv : y ≤ 2 * (x-y) * (r+1) := by
    have := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hxy)
    rw [mul_assoc,mul_comm (x+y),hh,mul_one] at this
    linarith
  change ((r+1) * x)⁻¹ ≤ 2 / y - 2 / x
  field_simp
  linarith

theorem power_partial (n : ℕ) :
    ∑ i ∈ Finset.range n, power ((i:ℝ)+1) ≤ 3 - 2 / √(n:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    by_cases hn : n = 0
    · norm_num [hn,power]
    have hn' : 0 < (n:ℝ) := by positivity
    linarith [power_le hn']

theorem radial_sum (h : Width) :
    ∑ i ∈ Finset.range ⌊2/h.val⌋₊, 32 * (power ((i:ℝ)+1) + h.val) ≤ CK := by
  have hp := h.property.1
  have hm := Nat.floor_le (show 0 ≤ 2/h.val by positivity)
  have hs : ∑ i ∈ Finset.range ⌊2/h.val⌋₊, power ((i:ℝ)+1) ≤ 3 :=
    (power_partial _).trans (sub_le_self _ (by positivity))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,CK]
  linarith [(le_div_iff₀ hp).mp hm]

variable {Λ r d : ℝ}

theorem width_sq (hΛ : 1 ≤ Λ) : (width hΛ).val ^ 2 = Λ⁻¹ := by
  have hp := zero_lt_one.trans_le hΛ
  change (Λ^(-(1/2:ℝ)))^2 = _
  rw [Real.rpow_neg hp.le,inv_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt hp.le]

theorem nonneg (hΛ : 1 ≤ Λ) (hd : 0 ≤ d) : 0 ≤ K₁ Λ d := by
  have hp := zero_lt_one.trans_le hΛ
  unfold K₁
  positivity

theorem ring_le (hΛ : 1 ≤ Λ) (hr : 0 < r) (hd : r * (width hΛ).val ≤ d) :
    r * K₁ Λ d ≤ power r + (width hΛ).val := by
  let h := (width hΛ).val
  have hp : 0 < h := (width hΛ).property.1
  have hd' := (mul_pos hr hp).trans_le hd
  have hs : √(h / d) ≤ (√r)⁻¹ := by
    rw [← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    exact (div_le_iff₀ hd').mpr ((le_inv_mul_iff₀ hr).mpr hd)
  have he : r * K₁ Λ d = r * h^2 * (d ^ 2)⁻¹ * √(h/d) + r * h^2 / d := by
    unfold K₁
    rw [← width_sq hΛ]
    change r * (h^2 * (d^2)⁻¹ * (√(h/d)+d)) = _
    field_simp
  rw [he]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ r * h^2 * ((r*h)^2)⁻¹ * (√r)⁻¹ := by gcongr
      _ = power r := by unfold power; field_simp
  · rw [div_le_iff₀ hd']
    nlinarith [mul_le_mul_of_nonneg_left hd hp.le]

end Kernel

end Curvature.Initial.ScalarAssembly
