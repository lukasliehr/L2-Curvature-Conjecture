import Curvature.Extension.Classical.Interior.Holder.Jet

/-!
# Recovering the stated Hölder norm on the fixed annulus

Short segments are contained in the controlled neighbourhood. For more
distant pairs the two pointwise bounds give a Lipschitz bound with the
reciprocal of the neighbourhood width. This argument does not require the
annulus itself to be convex.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Interior.Holder

open Sobolev Weighted

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : X → V} {x y : X} {R D α : ℝ} {m n : ℕ}

theorem shell_mem (hR : 0 < R) (hx : x ∈ shellA) : x ∈ thickening R shellA :=
  ball_subset_thickening hx R (mem_ball_self hR)

private theorem partial_eq {s : Set X} (hs : IsOpen s) (hu : ∀ x ∈ s, ContDiffAt ℝ ∞ u x)
    (β : Weighted.Index) (hx : x ∈ s) :
    let l := coordinateDirections β
    classicalPartial β u x = iteratedFDeriv ℝ l.length u x l.get := by
  let l := coordinateDirections β
  have hc : ContDiffOn ℝ l.length u s := fun z hz ↦
    ((hu z hz).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffWithinAt
  have he := directional_eq_iteratedFDeriv hs hc le_rfl l.get hx
  rw [List.ofFn_get] at he
  exact he

private theorem partial_unit (β : Weighted.Index) (i : Fin (coordinateDirections β).length) :
    ‖(coordinateDirections β).get i‖ = 1 := by
  have h := (coordinateDirections β).get_mem i
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  rw [(List.mem_replicate.mp hj).2]
  exact norm_axis j

def holderFactor (R α : ℝ) := max 1 (2 / R) * (8 : ℝ) ^ (1-α)

theorem holderFactor_nonneg (R α : ℝ) : 0 ≤ holderFactor R α :=
  mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity)

private theorem difference (hR : 0 < R) (hD : 0 ≤ D)
    (hu : ∀ z ∈ thickening R shellA, ContDiffAt ℝ ∞ u z)
    (hb : ∀ z ∈ thickening R shellA, ∀ i ≤ m+1, ‖iteratedFDeriv ℝ i u z‖ ≤ D)
    (hn : n ≤ m) (hx : x ∈ shellA) (hy : y ∈ shellA) :
    ‖iteratedFDeriv ℝ n u x - iteratedFDeriv ℝ n u y‖ ≤ max 1 (2 / R) * D * ‖x-y‖ := by
  by_cases h : ‖x-y‖ < R
  · have hs := ball_subset_thickening hy R
    have hc (z) (hz : z ∈ ball y R) : DifferentiableAt ℝ (iteratedFDeriv ℝ n u) z :=
      (hu z (hs hz)).differentiableAt_iteratedFDeriv (by
        exact_mod_cast (show (↑n : ℕ∞) < ⊤ from WithTop.coe_lt_top _))
    have hd (z) (hz : z ∈ ball y R) : ‖fderiv ℝ (iteratedFDeriv ℝ n u) z‖ ≤ D := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hb z (hs hz) _ (by omega)
    apply ((convex_ball y R).norm_image_sub_le_of_norm_fderiv_le hc hd
      (mem_ball_self hR) (mem_ball_iff_norm.mpr h)).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD (le_max_left _ _)) (norm_nonneg _)
  · have hr := le_of_not_gt h
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hb x (shell_mem hR hx) n (by omega))
      (hb y (shell_mem hR hy) n (by omega))).trans
    calc
      D + D = (2 / R) * D * R := by field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hD) hr hR.le
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hD)

theorem partial_bound (hR : 0 < R)
    (hu : ∀ z ∈ thickening R shellA, ContDiffAt ℝ ∞ u z)
    (hb : ∀ z ∈ thickening R shellA, ∀ i ≤ m+1, ‖iteratedFDeriv ℝ i u z‖ ≤ D)
    (β : JetIndex m) (hx : x ∈ shellA) : ‖classicalPartial β.val u x‖ ≤ D := by
  rw [partial_eq isOpen_thickening hu _ (shell_mem hR hx)]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  simp_rw [partial_unit, Finset.prod_const_one, mul_one]
  exact hb _ (shell_mem hR hx) _ ((coordinateDirections_length _).le.trans
    ((Sobolev.mem_indices.mp β.property).trans (Nat.le_succ _)))

theorem partial_holder (hR : 0 < R) (hD : 0 ≤ D) (ha : α ≤ 1)
    (hu : ∀ z ∈ thickening R shellA, ContDiffAt ℝ ∞ u z)
    (hb : ∀ z ∈ thickening R shellA, ∀ i ≤ m+1, ‖iteratedFDeriv ℝ i u z‖ ≤ D)
    (β : JetIndex m) : holderSeminorm shellA α (classicalPartial β.val u) ≤
      ENNReal.ofReal (holderFactor R α * D) := by
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦ ENNReal.ofReal_le_ofReal ?_
  have hp := norm_sub_pos_iff.mpr hxy
  have hr : ‖x-y‖ ≤ 8 := (norm_sub_le _ _).trans (by linarith [hx.2,hy.2])
  let l := coordinateDirections β.val
  have hl : l.length ≤ m := (coordinateDirections_length _).le.trans
    (Sobolev.mem_indices.mp β.property)
  have he : ‖classicalPartial β.val u x - classicalPartial β.val u y‖ ≤
      max 1 (2 / R) * D * ‖x-y‖ := by
    rw [partial_eq isOpen_thickening hu _ (shell_mem hR hx),
      partial_eq isOpen_thickening hu _ (shell_mem hR hy)]
    apply le_trans _ (difference hR hD hu hb hl hx hy)
    simpa only [sub_apply, l, partial_unit, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ l.length u x - iteratedFDeriv ℝ l.length u y).le_opNorm l.get
  apply (div_le_div_of_nonneg_right he (Real.rpow_nonneg hp.le α)).trans
  have hm := Real.rpow_le_rpow hp.le hr (sub_nonneg.mpr ha)
  rw [Real.rpow_sub hp, Real.rpow_one] at hm
  rw [mul_div_assoc, holderFactor, mul_right_comm (max _ _) _ D]
  exact mul_le_mul_of_nonneg_left hm
    (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hD)

def normFactor (m : ℕ) (R α : ℝ) :=
  (Fintype.card (JetIndex m) : ℝ) * (1 + holderFactor R α)

theorem normFactor_nonneg (m : ℕ) (R α : ℝ) : 0 ≤ normFactor m R α :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (holderFactor_nonneg R α))

theorem norm_bound (hR : 0 < R) (hD : 0 ≤ D) (ha : α ≤ 1)
    (hu : ∀ z ∈ thickening R shellA, ContDiffAt ℝ ∞ u z)
    (hb : ∀ z ∈ thickening R shellA, ∀ i ≤ m+1, ‖iteratedFDeriv ℝ i u z‖ ≤ D) :
    holderNorm shellA m α u ≤ ENNReal.ofReal (normFactor m R α * D) := by
  have hh := holderFactor_nonneg R α
  have he : normFactor m R α * D = (Fintype.card (JetIndex m) : ℝ) * D +
      Fintype.card (JetIndex m) * (holderFactor R α * D) := by unfold normFactor; ring
  rw [he, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, holderNorm]
  apply add_le_add
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro β _
    apply iSup₂_le
    intro x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (partial_bound hR hu hb β hx)
  · apply le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun β _ ↦ partial_holder hR hD ha hu hb β

end Curvature.Extension.Classical.Interior.Holder
