import Curvature.Restart.WeightedData.Rates
import Curvature.Restart.WeightedData.Integrable
import Curvature.Restart.WeightedTransport

/-!
# A single majorant for the spatial energy errors

Normalize each linear factor by a common nonnegative size. This
retains a single unweighted derivative of k, needed when a spatial
derivative lands on the annular cutoff.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


open Transport (Bound)

def budget (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ζ m x * ((weight x)⁻¹ * ‖g x - I‖) + ζ m x * ‖D 1 g x‖ + ζ m x * ‖k x‖ +
    m x * error g k n x + ‖D 1 k x‖

namespace Energy

structure Sample (Λ M : ℝ) where
  R : ℝ
  b : ℝ
  g : ℝ → X → Mat
  k : ℝ → X → Mat
  n : ℝ → X → ℝ
  m : X → ℝ
  t : ℝ
  x : X
  evol : Evolution R Λ M b g k n
  time : t ∈ Ico 0 b
  inside : x ∈ exterior R
  cut : Multiplier R M m
  le : m x ≤ weight x

namespace Sample
variable {Λ M : ℝ} (z : Sample Λ M)
abbrev G := z.g z.t
abbrev K₀ := z.k z.t
abbrev N₀ := z.n z.t
abbrev μ := z.m z.x
abbrev χ₀ := ζ z.m z.x
abbrev a := (z.G z.x)⁻¹
abbrev da := metricRate z.G z.K₀ z.N₀ z.x
abbrev S := budget z.G z.K₀ z.N₀ z.m z.x
abbrev E := error z.G z.K₀ z.N₀ z.x
abbrev τ : Transport.Sample Λ M := ⟨z.R,z.G,z.K₀,z.N₀,z.x,z.evol.slice z.t z.time,z.inside⟩
theorem slice : Slice z.R Λ M z.G z.K₀ z.N₀ := z.evol.slice z.t z.time
theorem cut_nonneg : 0 ≤ z.μ := z.cut.nonneg z.x z.inside
theorem weight_pos : 0 < weight z.x := Weighted.weight_pos _
theorem zero : 0 ≤ z.χ₀ := div_nonneg z.cut_nonneg z.weight_pos.le
theorem one : z.χ₀ ≤ 1 := (div_le_one z.weight_pos).mpr z.le
theorem chi_le : z.χ₀ ≤ z.μ := div_le_self z.cut_nonneg (Weighted.weight_ge_one _)
theorem error_nonneg : 0 ≤ z.E := Transport.E_nonneg z.τ

theorem majorant :
    z.χ₀ * ((weight z.x)⁻¹ * ‖z.G z.x - I‖) ≤ z.S ∧
    z.χ₀ * ‖D 1 z.G z.x‖ ≤ z.S ∧ z.χ₀ * ‖z.K₀ z.x‖ ≤ z.S ∧
    z.μ * z.E ≤ z.S ∧ ‖D 1 z.K₀ z.x‖ ≤ z.S := by
  have hc := z.zero
  have hw := z.weight_pos
  have hm := z.cut_nonneg
  have he := z.error_nonneg
  change _ ≤ z.χ₀ * ((weight z.x)⁻¹ * ‖z.G z.x - I‖) + z.χ₀ * ‖D 1 z.G z.x‖ +
    z.χ₀ * ‖z.K₀ z.x‖ + z.μ * z.E + ‖D 1 z.K₀ z.x‖ ∧ _
  have hs : z.S = z.χ₀ * ((weight z.x)⁻¹ * ‖z.G z.x - I‖) + z.χ₀ * ‖D 1 z.G z.x‖ +
    z.χ₀ * ‖z.K₀ z.x‖ + z.μ * z.E + ‖D 1 z.K₀ z.x‖ := rfl
  rw [hs]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem nonneg : 0 ≤ z.S := (norm_nonneg _).trans z.majorant.2.2.2.2

theorem dk_entry (p i j : Idx) : |K z.K₀ p i j z.x| ≤ ‖D 1 z.K₀ z.x‖ := by
  rw [D_K z.slice.k_smooth z.inside,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (Karray z.K₀ z.x) (p,i,j)

theorem dh_entry (p r i j : Idx) : |H z.G p r i j z.x| ≤ z.E := by
  refine le_trans ?_ (Transport.ddg_le z.τ)
  rw [D_H z.slice.g_smooth z.inside,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (Harray z.G z.x) (p,r,i,j)).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

theorem all_le :
    ‖Farray z.K₀ z.N₀ z.x‖ ≤ Transport.scale Λ M * z.E ∧
    ‖Garray z.G z.K₀ z.N₀ z.x‖ ≤ Transport.scale Λ M * z.E ∧
    ‖Varray z.G z.N₀ z.x‖ ≤ Transport.scale Λ M * z.E ∧
    ‖𝒟array z.G z.K₀ z.x‖ ≤ Transport.scale Λ M * z.E := by
  have h := z.evol.error_le z.time z.inside
  refine ⟨le_trans ?_ h,le_trans ?_ h,le_trans ?_ h,le_trans ?_ h⟩ <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

end Sample

variable {Λ M : ℝ}
local notation "Pt" => Sample Λ M
local notation "U" => (fun _ : Pt => (1:ℝ))
local notation "B" => (fun z : Pt => Sample.S z)

theorem inv (i j : Idx) : Bound U (fun z => z.a i j) :=
  ⟨|Λ|,abs_nonneg _,fun z => by
    rw [mul_one]
    exact (z.slice.inv_le z.inside i j).trans (le_abs_self Λ)⟩

theorem rate (i j : Idx) : Bound U (fun z => z.da i j) :=
  ⟨transportLowCost Λ M,transportLowCost_nonneg ..,
    fun z => by rw [mul_one]; exact z.evol.dtInverse_le z.time z.inside i j⟩

theorem raw_K (p i j : Idx) : Bound B (fun z => K z.K₀ p i j z.x) :=
  Bound.of_le fun z => (z.dk_entry ..).trans z.majorant.2.2.2.2

theorem cut_K (p i j : Idx) : Bound B (fun z => z.μ * K z.K₀ p i j z.x) := by
  refine Bound.of_le fun z => ?_
  rw [abs_mul,abs_of_nonneg z.cut_nonneg]
  exact (mul_le_mul_of_nonneg_left ((z.dk_entry ..).trans (Transport.dk_le z.τ))
    z.cut_nonneg).trans z.majorant.2.2.2.1

theorem cut_H (p r i j : Idx) : Bound B (fun z => z.μ * H z.G p r i j z.x) := by
  refine Bound.of_le fun z => ?_
  rw [abs_mul,abs_of_nonneg z.cut_nonneg]
  exact (mul_le_mul_of_nonneg_left (z.dh_entry ..) z.cut_nonneg).trans z.majorant.2.2.2.1

theorem weighted_error {f : Pt → ℝ} (hf : ∀ z, |f z| ≤ Transport.scale Λ M * z.E) :
    Bound B (fun z => z.μ * f z) := by
  refine ⟨_,Transport.scale_nonneg Λ M,fun z => ?_⟩
  rw [abs_mul,abs_of_nonneg z.cut_nonneg]
  refine (mul_le_mul_of_nonneg_left (hf z) z.cut_nonneg).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left z.majorant.2.2.2.1 (Transport.scale_nonneg ..)

theorem cut_F (p r i j : Idx) : Bound B (fun z => z.μ * F z.K₀ z.N₀ p r i j z.x) :=
  weighted_error fun z => (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le (Farray z.K₀ z.N₀ z.x) (p,r,i,j)).trans z.all_le.1)

theorem cut_G (p i j : Idx) : Bound B (fun z => z.μ * G z.G z.K₀ z.N₀ p i j z.x) :=
  weighted_error fun z => (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le (Garray z.G z.K₀ z.N₀ z.x) (p,i,j)).trans z.all_le.2.1)

theorem cut_V (p j : Idx) : Bound B (fun z => z.μ * V z.G z.N₀ p j z.x) :=
  weighted_error fun z => (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le (Varray z.G z.N₀ z.x) (p,j)).trans z.all_le.2.2.1)

theorem cut_D (p j : Idx) : Bound B (fun z => z.μ * 𝒟 z.G z.K₀ p j z.x) :=
  weighted_error fun z => (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le (𝒟array z.G z.K₀ z.x) (p,j)).trans z.all_le.2.2.2)

end Energy
end Curvature.Restart.Exterior
