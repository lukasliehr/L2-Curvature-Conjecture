import Curvature.Einstein.EndWaves.Transfer.Bounds
import Curvature.Einstein.EndWaves.Transfer.Signed
import Curvature.Einstein.EndWaves.Transfer.Error

/-!
# Pointwise residual of the weighted equation

The multiplier derivative occurs with a plus sign, from the left-hand
side of the symmetric equation. The cubic term is kept with the factor
pU to which the homogeneous Sobolev inequality will be applied.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis)
open Iteration (Domain)
open Reduction (State E A₀ A)

def factor (C : ℝ) := (6+C)*C

namespace Window
variable {Λ L C T t : ℝ} {g : X → Sym 4} {p : Domain → ℝ} (h : Window Λ L T g)
    (hp : Cutoff p)
local notation "I" => Icc (-T) T
include h hp

theorem residual_eq (ht : t ∈ I) (x : Domain) (i : Fin 3) :
    let U := stateRow g t x
    let Y := gradient g t x
    let z := metricRow g t x
    residual p g i t x =
      p x • variation z (Reduction.row i.succ U) U (velocity g t x) (Y i) Y +
        ∑ j : Fin 3, fderiv ℝ p x (axis j) • A z j (Y i) := by
  intro U Y z
  have he (j : Fin 3) : Iteration.spatial (W p g i) j t x =
      p x • fderiv ℝ (fun y => gradient g t y i) x (axis j) +
      fderiv ℝ p x (axis j) • Y i := by
    unfold Iteration.spatial W
    rw [fderiv_fun_smul (hp.smooth.differentiable (by simp) x)
      ((h.component_smooth ht i).differentiable (by simp) x)]
    rfl
  have hd := h.differentiate ht x i
  dsimp only at hd
  dsimp only [U,Y,z,residual,weightedVelocity]
  rw [← hd]
  simp only [he,map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_add,add_assoc]
  rfl

theorem residual_le (hc : Cost Λ C) (ht : t ∈ I) (x : Domain) (i : Fin 3) :
    ‖residual p g i t x‖ ≤ factor C *
      (Weighted.C₂.toReal * L * ‖(p • gradient g t) x‖ +
        ‖(p • stateRow g t) x‖ * ‖stateRow g t x‖ ^ 2) +
      3 * C * ‖(speed p • pair g t) x‖ := by
  let U := stateRow g t x
  let Y := gradient g t x
  let z := metricRow g t x
  let R := variation z (Reduction.row i.succ U) U (velocity g t x) (Y i) Y
  have hC := hc.nonneg
  have hf : 0 ≤ factor C := by unfold factor; positivity
  have hb : ‖R‖ ≤ factor C * (‖U‖ * (‖Y‖ + ‖U‖ ^ 2)) :=
    hc.variation_bound (h.values_at ht x) _ _ _ _ _ (Reduction.row_le _ _)
      (PiLp.norm_apply_le _ _) (h.equation ht x).2.2
  have hv : ‖p x • R‖ ≤ factor C *
      (Weighted.C₂.toReal * L * ‖(p • gradient g t) x‖ +
        ‖(p • stateRow g t) x‖ * ‖U‖ ^ 2) := by
    rw [norm_smul,Pi.smul_apply',Pi.smul_apply',norm_smul,norm_smul]
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    have he : ‖U‖ ≤ Weighted.C₂.toReal * L := h.state_bound ht x
    calc
      _ = factor C * (‖U‖ * (‖p x‖ * ‖Y‖) + ‖p x‖ * ‖U‖ * ‖U‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right he (by positivity)) _) hf
  have hl (j : Fin 3) : ‖fderiv ℝ p x (axis j) • A z j (Y i)‖ ≤
      C * ‖(speed p • pair g t) x‖ := by
    have hu : ‖Y i‖ ≤ ‖pair g t x‖ :=
      (PiLp.norm_apply_le Y i).trans (WithLp.norm_snd_le _ (pair g t x))
    have hj : ‖fderiv ℝ p x (axis j)‖ ≤ speed p x :=
      ((fderiv ℝ p x).le_opNorm _).trans_eq (by simp [speed])
    rw [norm_smul,Pi.smul_apply',norm_smul,speed,norm_norm]
    exact (mul_le_mul hj (((A z j).le_of_opNorm_le (hc.space _ (h.values_at ht x) j) _).trans
      (mul_le_mul_of_nonneg_left hu hC)) (norm_nonneg _) (norm_nonneg _)).trans_eq (by unfold speed; ring)
  rw [h.residual_eq hp ht x i]
  refine (norm_add_le _ _).trans (add_le_add hv ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j _ => hl j).trans_eq ?_)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Window
end Curvature.Einstein.EndWaves.Transfer
