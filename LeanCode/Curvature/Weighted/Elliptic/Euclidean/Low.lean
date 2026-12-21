import Curvature.Weighted.EllipticNorms
import Curvature.Weighted.Products
import Curvature.Graph.WeakCoordinates

/-!
# Low derivatives of one Euclidean partition member

Lemma 16.29 (`st:fm016-3:low-derivatives`). The order-one weighted
norm of the gradient is controlled by the original order-two norm.
Passing to an ordered array counts a mixed Hessian entry at most twice.
The weak gradient is represented in precisely the same coordinates
as the first derivative used for changes of chart.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis Gradient)

variable {v : X → ℝ} {δ : ℝ}

theorem dual_axis (u : X) (i : Fin 3) : innerSL ℝ u (axis i) = u i := by
  simp [innerSL_apply_apply,axis,EuclideanSpace.inner_single_right]

theorem dual_eq {L : X →L[ℝ] ℝ} {u : X} (h : ∀ i, L (axis i) = u i) :
    L = innerSL ℝ u := by
  ext x
  rw [← Sobolev.sum_coord_axis x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h,dual_axis]

theorem first_eq (Ω : Region) (v : X → ℝ) (x : X) :
    Graph.first Ω v x = innerSL ℝ (gradient Ω v x : X) :=
  dual_eq fun i => Graph.first_axis i x

theorem first_norm (Ω : Region) (v : X → ℝ) (x : X) :
    ‖Graph.first Ω v x‖ = ‖gradient Ω v x‖ := by
  rw [first_eq,innerSL_apply_norm]

theorem second_weight (hv : MemWeighted ⊤ 2 δ v) :
    eLpNorm (powWeight (1/2-δ) (hessian ⊤ v)) 2 volume ≤
      ENNReal.ofReal (√2) * weightedNorm ⊤ 2 δ v := by
  have he : ellipticNorm 2 δ v ≤ ENNReal.ofReal (√2) * weightedNorm ⊤ 2 δ v := by
    simpa [Nat.factorial] using (ordered_weight_comparison hv.1 δ).2
  refine le_trans (le_of_sq_eNorm ?_) he
  rw [ellipticNorm_two_sq]
  exact le_add_self

theorem remove_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (f : X → E) (p : ℝ≥0∞) :
    eLpNorm f p volume ≤ eLpNorm (powWeight t f) p volume :=
  eLpNorm_mono fun x => by
    rw [powWeight_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (weight_ge_one x) ht)

theorem hessian_two (hd : δ ≤ 0) (hv : MemWeighted ⊤ 2 δ v) :
    eLpNorm (hessian ⊤ v) 2 volume ≤ ENNReal.ofReal (√2) * weightedNorm ⊤ 2 δ v :=
  (remove_weight (by linarith : 0 ≤ 1/2-δ) _ _).trans (second_weight hv)

theorem gradient_weighted (hv : MemWeighted ⊤ 2 δ v) :
    MemWeighted ⊤ 1 (δ-1) (gradient ⊤ v) ∧
    weightedNorm ⊤ 1 (δ-1) (gradient ⊤ v) ≤
      ENNReal.ofReal (√2) * weightedNorm ⊤ 2 δ v := by
  have hw := hv.1.weak_derivative_gradient
  have hg := local_of_gradient (hv.1.of_le (by decide : 1 ≤ 2)).gradient_local hv.1.hessian_local hw
  have he := hg.gradient_unique hw
  rw [vol_top] at he
  have hh : ellipticNorm 1 (δ-1) (gradient ⊤ v) ≤ ellipticNorm 2 δ v := by
    apply le_of_sq_eNorm
    rw [ellipticNorm_one_sq,ellipticNorm_two_sq,
      show -(δ-1)-3/2 = -δ-1/2 by ring, show -(δ-1)-1/2 = 1/2-δ by ring]
    refine add_le_add le_add_self (le_of_eq (congrArg (· ^ 2) (eLpNorm_congr_ae ?_)))
    filter_upwards [he] with x hx using by rw [powWeight,powWeight,hx]
  refine ⟨mem_elliptic_iff.mpr ⟨hg,hh.trans_lt (mem_elliptic_iff.mp hv).2⟩,
    ((ordered_weight_comparison hg _).1.trans hh).trans ?_⟩
  simpa [Nat.factorial] using (ordered_weight_comparison hv.1 δ).2

def lowCost (δ : ℝ) : ℝ≥0∞ :=
  pointConstant δ + (sixConstant (δ-1) ^ (1/2:ℝ) + fourConstant (δ-1)) * ENNReal.ofReal (√2)

theorem lowCost_finite (δ : ℝ) : lowCost δ < ⊤ := by
  exact ENNReal.add_lt_top.mpr ⟨pointConstant_lt_top _,ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (sixConstant_lt_top _).ne,fourConstant_lt_top _⟩) ENNReal.ofReal_lt_top⟩

theorem first_three (hv : MemWeighted ⊤ 1 δ (gradient ⊤ v)) :
    eLpNorm (powWeight (firstWeight δ - 1/2) (gradient ⊤ v)) 3 volume ≤
      sixConstant δ ^ (1/2:ℝ) * weightedNorm ⊤ 1 δ (gradient ⊤ v) := by
  refine hv.three.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow hv.zero_bound (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (ENNReal.rpow_le_rpow hv.firstA_bound (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_left_comm,← ENNReal.rpow_add_of_nonneg
    _ _ (by norm_num) (by norm_num),show (1/2 + 1/2:ℝ) = 1 by norm_num, ENNReal.rpow_one]

theorem gradient_bound (hd : δ ≤ 0) (hv : MemWeighted ⊤ 2 δ v) (p : ℝ≥0∞)
    (hp : p ∈ ({3,4} : Set ℝ≥0∞)) :
    eLpNorm (gradient ⊤ v) p volume ≤ lowCost δ * weightedNorm ⊤ 2 δ v := by
  obtain ⟨hg,hb⟩ := gradient_weighted hv
  rw [lowCost,add_mul,mul_assoc]
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [add_mul]
  rcases hp with rfl|hp
  · exact (remove_weight (by unfold firstWeight; linarith : 0 ≤ firstWeight (δ-1)-1/2)
      _ _).trans ((first_three hg).trans le_self_add)
  · obtain rfl : p = 4 := hp
    exact (remove_weight (by unfold firstWeight; linarith : 0 ≤ firstWeight (δ-1)-1/4)
      _ _).trans (hg.four_bound.trans le_add_self)

theorem euclidean_low {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v : X → ℝ}, MemWeighted ⊤ 2 δ v →
      ∃ z, Continuous z ∧ z =ᵐ[volume] v ∧
        (∀ x, ENNReal.ofReal (weight x ^ (-δ)) * ‖z x‖ₑ ≤ C * weightedNorm ⊤ 2 δ v) ∧
        ∀ p ∈ ({3,4} : Set ℝ≥0∞), eLpNorm (gradient ⊤ v) p volume ≤ C * weightedNorm ⊤ 2 δ v := by
  refine ⟨lowCost δ,lowCost_finite δ,fun {v} hv => ?_⟩
  obtain ⟨z,⟨hc,he,hb,_⟩,_⟩ := hv.pointwise
  refine ⟨z,hc,he,fun x => ?_,gradient_bound hd.2.le hv⟩
  have h := (le_iSup (fun x => ‖powWeight (-δ) z x‖ₑ) x).trans hb
  rw [← ofReal_norm,powWeight_norm,ENNReal.ofReal_mul
    (Real.rpow_pos_of_pos (weight_pos x) _).le,ofReal_norm] at h
  exact h.trans (mul_le_mul_left le_self_add _)

end Curvature.Weighted.Elliptic
