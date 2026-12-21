import Curvature.Restart.WeightedData.Lower
import Curvature.Restart.WeightedData.Coefficients

/-!
# Uniform bound of the differentiated density modulo divergences

The common pointwise bound depends only on the two slice constants.
The number of entries is finite and independent of the annulus.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (Bound Diff)
namespace Energy
variable {Λ M : ℝ}
local notation "Pt" => Sample Λ M
local notation "U" => (fun _ : Pt => (1:ℝ))
local notation "B" => (fun z : Pt => Sample.S z)
local notation "Q" => (fun z : Pt => Sample.S z * Sample.S z)


theorem coeff_bound : Bound Q (fun z => coeffRate z.G z.K₀ z.N₀ z.m z.x) := by
  simp only [coeffRate,coefficientK,coefficientH,mul_add,Finset.mul_sum]
  refine Bound.add ?_ ?_
  · refine Bound.sum fun p => Bound.sum fun i => Bound.sum fun j => Bound.sum fun l =>
      Bound.sum fun d => ?_
    have a := ((rate (Λ := Λ) (M := M) i l).left (inv j d)).add ((inv i l).left (rate j d))
    refine (a.left ((cut_K p i j).mul (cut_K p l d))).congr fun z => ?_
    simp only [Sample.μ,Sample.a,Sample.da,Karray,WithLp.ofLp_toLp]
    ring
  · refine Bound.sum fun p => Bound.sum fun i => Bound.sum fun j => Bound.sum fun l =>
      Bound.sum fun d => Bound.sum fun r => Bound.sum fun t => ?_
    have a := ((rate (Λ := Λ) (M := M) i l).left (inv j d)).add ((inv i l).left (rate j d))
    have c := (a.left (inv r t)).add (((inv i l).left (inv j d)).left (rate r t))
    refine (c.left ((cut_H p r i j).mul (cut_H p t l d))).congr fun z => ?_
    simp only [Sample.μ,Sample.a,Sample.da,Harray,WithLp.ofLp_toLp]
    ring

theorem forcing_bound : Bound Q (fun z => forcingRate z.G z.K₀ z.N₀ z.m z.x) := by
  simp only [forcingRate,pairK,pairH,mul_add,Finset.mul_sum]
  refine Bound.add ?_ ?_
  · refine Bound.sum fun p => Bound.sum fun i => Bound.sum fun j => Bound.sum fun l =>
      Bound.sum fun d => ?_
    refine ((((inv (Λ := Λ) (M := M) i l).left (inv j d)).left
      ((cut_K p i j).mul (cut_G p l d))).scale 2).congr fun z => ?_
    simp only [Sample.μ,Sample.a,Karray,Garray,WithLp.ofLp_toLp]
    ring
  · refine Bound.sum fun p => Bound.sum fun i => Bound.sum fun j => Bound.sum fun l =>
      Bound.sum fun d => Bound.sum fun r => Bound.sum fun t => ?_
    refine (((((inv (Λ := Λ) (M := M) i l).left (inv j d)).left (inv r t)).left
      ((cut_F p r i j).mul (cut_H p t l d))).scale 2).congr fun z => ?_
    simp only [Sample.μ,Sample.a,Harray,Farray,WithLp.ofLp_toLp]
    ring

theorem lower_metric (i j : Idx) :
    Bound B (fun z => z.χ₀ * ((weight z.x)⁻¹ * (z.G z.x i j - I i j))) := by
  refine Bound.of_le fun z => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg z.zero,abs_of_nonneg (inv_nonneg.mpr z.weight_pos.le)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (entry_le (z.G z.x - I) i j)
    (inv_nonneg.mpr z.weight_pos.le)) z.zero).trans z.majorant.1

theorem lower_gradient (p i j : Idx) :
    Bound B (fun z => z.χ₀ * K z.G p i j z.x) := by
  refine Bound.of_le fun z => ?_
  rw [abs_mul,abs_of_nonneg z.zero,Transport.K_apply z.slice.g_smooth z.inside]
  exact (mul_le_mul_of_nonneg_left ((entry_le _ i j).trans (part_le z.G z.x p))
    z.zero).trans z.majorant.2.1

theorem lower_second (i j : Idx) : Bound B (fun z => z.χ₀ * z.K₀ z.x i j) := by
  refine Bound.of_le fun z => ?_
  rw [abs_mul,abs_of_nonneg z.zero]
  exact (mul_le_mul_of_nonneg_left (entry_le _ _ _) z.zero).trans z.majorant.2.2.1

theorem rate_metric (i j : Idx) :
    Bound B (fun z => z.χ₀ * ((weight z.x)⁻¹ * derivWithin (fun s => z.g s z.x i j) (Ici 0) z.t)) := by
  refine ⟨2,by norm_num,fun z => ?_⟩
  have hn := (z.slice.range z.x z.inside)
  dsimp only
  erw [z.evol.dtg z.t z.time z.x z.inside i j,abs_mul,abs_of_nonneg z.zero,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr z.weight_pos.le),
    abs_mul,abs_mul,abs_of_pos hn.1,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := inv_le_one_of_one_le₀ (Weighted.weight_ge_one z.x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z.majorant.2.2.1 (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hn.1.le) (abs_nonneg _)) he) ?_) z.zero
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hn.2) (entry_le _ _ _)
    (abs_nonneg _) (by norm_num)

theorem rate_gradient (p i j : Idx) :
    Bound B (fun z => z.χ₀ * derivWithin (fun s => K (z.g s) p i j z.x) (Ici 0) z.t) := by
  have hc := transportLowCost_nonneg Λ M
  refine ⟨2 * transportLowCost Λ M,by positivity,fun z => ?_⟩
  rw [abs_mul,abs_of_nonneg z.zero]
  refine (mul_le_mul_of_nonneg_left (z.evol.dtDg_entry_le z.time z.inside p i j) z.zero).trans ?_
  rw [mul_left_comm,mul_add]
  have h := add_le_add z.majorant.2.2.1
    ((mul_le_of_le_one_left (norm_nonneg _) z.one).trans z.majorant.2.2.2.2)
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

theorem rate_second (i j : Idx) :
    Bound B (fun z => z.χ₀ * derivWithin (fun s => z.k s z.x i j) (Ici 0) z.t) := by
  have hc := transportLowCost_nonneg Λ M
  refine ⟨_,hc,fun z => ?_⟩
  rw [abs_mul,abs_of_nonneg z.zero]
  refine (mul_le_mul_of_nonneg_left (z.evol.dtK_entry_le z.time z.inside i j) z.zero).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right z.chi_le z.error_nonneg).trans
    z.majorant.2.2.2.1) hc

theorem lower_bound : Bound Q (fun z => lowRate z.g z.k z.m z.t z.x) := by
  unfold lowRate
  exact Bound.add (Bound.add
    (Bound.sum fun i => Bound.sum fun j => ((lower_metric i j).scale 2).mul (rate_metric i j))
    (Bound.sum fun p => Bound.sum fun i => Bound.sum fun j =>
      ((lower_gradient p i j).scale 2).mul (rate_gradient p i j)))
    (Bound.sum fun i => Bound.sum fun j => ((lower_second i j).scale 2).mul (rate_second i j))

theorem bound (Λ M : ℝ) :
    Bound (fun z : Sample Λ M => z.S * z.S) (fun z => remainderRate z.g z.k z.n z.m z.t z.x) :=
  ((((lower_bound.add coeff_bound).add forcing_bound).add wave_bound).sub gauge_bound).sub momentum_bound

end Energy
end Curvature.Restart.Exterior
