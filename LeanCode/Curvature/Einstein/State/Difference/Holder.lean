import Curvature.Einstein.State.Graph
import Curvature.Einstein.State.Difference.Pointwise
import Curvature.Einstein.TameProduct.Factors

/-!
# Hölder bounds for the difference source

For `st:fd029-3:iteration-bounds`, pair the metric difference in L⁶
with a coefficient in L³. The square of the old state is estimated
in L³ by its two L⁶ factors. Every bound is uniform on the time slab.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Iteration.Difference

open Reduction (E State)
open Weighted (MemSobolev unweightedNorm euclideanConstant)
open Sobolev (S₃ axis)

variable {T t H : ℝ} {Y : Field State} {N D : ℝ≥0∞}
local notation "I" => Icc (-T) T

theorem state_norms (h : Curve I ⊤ Y) (ht : t ∈ I) (hh : size 2 (Y t) ≤ H) :
    let A := euclideanConstant * ENNReal.ofReal H
    eLpNorm (Y t) ∞ volume ≤ A ∧ eLpNorm (Y t) 6 volume ≤ A ∧
      ∀ j, eLpNorm (spatial Y j t) 3 volume ≤ A := by
  intro A
  have hn (m : ℕ) (hm : m ≤ 2) : euclideanConstant * unweightedNorm ⊤ m (Y t) ≤ A := by
    have hu := ENNReal.ofReal_le_ofReal ((h.size_mono hm ht).trans hh)
    rw [size,ENNReal.ofReal_toReal (h.memSobolev m ht).2.ne] at hu
    exact mul_le_mul_right hu _
  refine ⟨(h.memSobolev 2 ht).sup_bound.trans (hn 2 le_rfl),
    (h.memSobolev 1 ht).six_three.1.trans (hn 1 (by norm_num)),fun j => ?_⟩
  have hp := (Tame.factor_three_six (h.smooth ht) (h.memSobolev 2 ht)
    (β := Mixed.unitIndex j) (by simp)).1.trans (hn 2 le_rfl)
  unfold Tame.factor at hp
  rw [eLpNorm_norm,Weighted.coordinateDirections_unit] at hp
  exact hp

private theorem gradient_sum {d : Fin 3 → Domain → State} (hc : ∀ i, Continuous (d i))
    (hd : ∀ j, eLpNorm (d j) 3 volume ≤ N) :
    eLpNorm (fun x => ∑ j, ‖d j x‖) 3 volume ≤ 3 * N := by
  have hh := eLpNorm_sum_le (f := fun i x => ‖d i x‖) (s := Finset.univ)
    (μ := volume) (fun i _ => (hc i).norm.aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 3)
  simp only [eLpNorm_norm] at hh
  refine hh.trans ((Finset.sum_le_sum fun i _ => hd i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem holder {x y : Domain → E} {u v : Domain → State} {d : Fin 3 → Domain → State}
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) (hv : Continuous v)
    (hc : ∀ i, Continuous (d i))
    (hu' : eLpNorm u ∞ volume ≤ N) (hv' : eLpNorm v ∞ volume ≤ N)
    (hv6 : eLpNorm v 6 volume ≤ N) (hd : ∀ j, eLpNorm (d j) 3 volume ≤ N)
    (he : eLpNorm (u-v) 2 volume ≤ D)
    (he' : eLpNorm (x-y) 6 volume ≤ ENNReal.ofReal S₃ * D) :
    eLpNorm (fun z => majorant (x z) (y z) (u z) (v z) (fun i => d i z)) 2 volume ≤
      ((N+N) + ENNReal.ofReal S₃ * (N*N + 3*N)) * D := by
  haveI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  let a := fun z => ‖u z‖ + ‖v z‖
  let b := fun z => ‖v z‖ * ‖v z‖
  let c := fun z => ∑ j, ‖d j z‖
  have ha : Continuous a := hu.norm.add hv.norm
  have hb : Continuous b := hv.norm.mul hv.norm
  have hc' : Continuous c := continuous_finsetSum _ fun i _ => (hc i).norm
  have ha' : eLpNorm a ∞ volume ≤ N+N := by
    refine (eLpNorm_add_le hu.norm.aestronglyMeasurable hv.norm.aestronglyMeasurable
      (by simp : (1:ℝ≥0∞) ≤ ⊤)).trans ?_
    rw [eLpNorm_norm,eLpNorm_norm]
    exact add_le_add hu' hv'
  have hb' : eLpNorm b 3 volume ≤ N*N := by
    have hw := eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 6) (r := 3)
      (μ := volume) hv.norm.aestronglyMeasurable hv.norm.aestronglyMeasurable
    rw [eLpNorm_norm] at hw
    exact hw.trans (mul_le_mul' hv6 hv6)
  have he'' : eLpNorm (b+c) 3 volume ≤ N*N + 3*N :=
    (eLpNorm_add_le hb.aestronglyMeasurable hc'.aestronglyMeasurable (by norm_num)).trans
      (add_le_add hb' (gradient_sum hc hd))
  have h₁ := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 (μ := volume)
    (hu.sub hv).norm.aestronglyMeasurable a
  rw [eLpNorm_norm] at h₁
  have h₂ := eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 3) (r := 2)
    (μ := volume) (hb.add hc').aestronglyMeasurable (hx.sub hy).norm.aestronglyMeasurable
  rw [eLpNorm_norm] at h₂
  have hm := eLpNorm_add_le (μ := volume)
    (ha.mul (hu.sub hv).norm).aestronglyMeasurable
    ((hx.sub hy).norm.mul (hb.add hc')).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine hm.trans ((add_le_add (h₁.trans (mul_le_mul' ha' he))
    (h₂.trans (mul_le_mul' he' he''))).trans_eq ?_)
  rw [mul_right_comm (ENNReal.ofReal S₃),← add_mul]

end Curvature.Einstein.Iteration.Difference
