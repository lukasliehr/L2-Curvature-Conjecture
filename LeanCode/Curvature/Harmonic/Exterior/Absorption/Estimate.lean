import Curvature.Harmonic.Exterior.Absorption.Remainder

/-!
# Absorbing the small second-order perturbation

The full Hessian of the compact product has exactly the L² norm
of its Laplacian. One half of that norm is absorbed on the left.
A measurable positive part handles the error majorant without
needing any regularity of its chosen representative.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open RicciCoordinates (Mat part)
open Sobolev Extension.Ball.Density
open Weighted (exterior vol)

variable {r N B D : ℝ} {θ W F : X → ℝ} {a : X → Mat 3}

open InteriorHessian (contract contract_one contract_bound matrix_bound hessian_eq_laplacian)

namespace Cutoff

def lap (v : X → ℝ) (x : X) := ∑ i, D₂ v x i i

variable (h : Cutoff r θ) (hw : ContDiffOn ℝ ∞ W (exterior (r+1)))

include h hw

theorem pointwise
    (ha : ∀ x ∈ (exterior (r+1) : Set X), ‖a x - 1‖ ≤ 1/2)
    (he : ∀ x ∈ (exterior (r+1) : Set X),
      |∑ i, ∑ j, a x i j * part i (part j W) x| ≤ F x) (x : X) :
    |lap (θ * W) x| ≤ |(θ * F) x| +
      (1/2 * ‖D₂ (θ * W) x‖ + 3 * ‖remainder θ W x‖) := by
  by_cases hx : x ∈ (exterior (r+1) : Set X)
  · let T := D₂ (θ * W) x
    have hh (i j : Fin 3) : part i (part j W) x = D₂ W x i j :=
      H_apply (hw.contDiffAt ((exterior _).isOpen.mem_nhds hx)) (axis i) (axis j)
    have hm : |contract (a x) (D₂ W x)| ≤ F x := by
      simpa only [hh,contract,smul_eq_mul] using he x hx
    have hq : |θ x * contract (a x) (D₂ W x)| ≤ |(θ * F) x| := by
      rw [Pi.mul_apply,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (abs_nonneg _)
    have h₁ : |contract (1-a x) T| ≤ 1/2 * ‖T‖ :=
      (contract_bound _ T).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_rev _ _).trans_le (ha x hx)) (norm_nonneg _))
    have h₂ : |contract (a x) (remainder θ W x)| ≤ 3 * ‖remainder θ W x‖ :=
      (contract_bound _ (remainder θ W x)).trans (mul_le_mul_of_nonneg_right (matrix_bound (ha x hx)) (norm_nonneg _))
    have h₃ : lap (θ * W) x = θ x * contract (a x) (D₂ W x) +
        (contract (1-a x) T + contract (a x) (remainder θ W x)) := by
      change ∑ i, T i i = _
      rw [← contract_one]
      have hsub : contract (1-a x) T = contract 1 T - contract (a x) T := by
        simp only [contract,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
      have hrem : contract (a x) (remainder θ W x) =
          contract (a x) T - θ x * contract (a x) (D₂ W x) := by
        change contract (a x) (T - θ x • D₂ W x) = _
        simp only [contract,smul_eq_mul,PiLp.sub_apply,PiLp.smul_apply,mul_sub,
          Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm (θ x)]
      rw [hsub,hrem]
      ring
    rw [h₃]
    exact (abs_add_le _ _).trans (add_le_add hq ((abs_add_le _ _).trans (add_le_add h₁ h₂)))
  · obtain ⟨_,hd,_⟩ := h.outside (W := W) hx
    rw [lap,hd]
    simp
    positivity

private theorem eq_lap : eLpNorm (D₂ (θ * W)) 2 volume = eLpNorm (lap (θ * W)) 2 volume := by
  have hh := hessian_eq_laplacian (h.product_smooth hw) h.compact.mul_right (Ω := ⊤)
    (subset_univ _)
  rw [Sobolev.Ball.size,Sobolev.Ball.size,Opens.coe_top,Measure.restrict_univ] at hh
  have hv : MemLp (D₂ (θ * W)) 2 volume :=
    (D₂_continuous (h.product_smooth hw)).memLp_of_hasCompactSupport (D₂_compact h.compact.mul_right)
  have hl : MemLp (lap (θ * W)) 2 volume :=
    memLp_finsetSum _ (fun i _ => (hv.eval_piLp i).eval_piLp i)
  exact (ENNReal.toReal_eq_toReal_iff' hv.2.ne hl.2.ne).mp hh

omit h hw in
private theorem dominated {v k : X → ℝ} (hv : MemLp v 2 volume) (hk : MemLp k 2 volume)
    (h : ∀ x, |v x| ≤ |F x| + k x) :
    eLpNorm v 2 volume ≤ eLpNorm F 2 volume + eLpNorm k 2 volume := by
  let m := fun x => max (|v x| - k x) 0
  have hm : AEStronglyMeasurable m volume :=
    (continuous_id.max (continuous_const (y := (0:ℝ)))).comp_aestronglyMeasurable
      (hv.1.norm.sub hk.1)
  have he : eLpNorm m 2 volume ≤ eLpNorm F 2 volume := by
    refine eLpNorm_mono fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ m x from le_max_right _ _),Real.norm_eq_abs]
    exact max_le (sub_le_iff_le_add.mpr (h x)) (abs_nonneg _)
  refine le_trans ?_ ((eLpNorm_add_le hm hk.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans
    (add_le_add he le_rfl))
  refine eLpNorm_mono_ae_real (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

theorem estimate (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B)
    (hw₁ : ∀ i, eLpNorm (part i W) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B)
    (ha : ∀ x ∈ (exterior (r+1) : Set X), ‖a x - 1‖ ≤ 1/2)
    (he : ∀ x ∈ (exterior (r+1) : Set X),
      |∑ i, ∑ j, a x i j * part i (part j W) x| ≤ F x)
    (hF : eLpNorm (θ * F) 2 volume ≤ ENNReal.ofReal D) :
    eLpNorm (D₂ (θ * W)) 2 volume ≤ ENNReal.ofReal (2 * D + 162 * cutoffConstant * B) := by
  let T := D₂ (θ * W)
  let t := (eLpNorm T 2 volume).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have hC := zero_le_one.trans cutoffConstant_ge
  have hv : MemLp T 2 volume :=
    (D₂_continuous (h.product_smooth hw)).memLp_of_hasCompactSupport (D₂_compact h.compact.mul_right)
  have hl : MemLp (lap (θ * W)) 2 volume :=
    memLp_finsetSum _ (fun i _ => (hv.eval_piLp i).eval_piLp i)
  obtain ⟨hr,hr'⟩ := h.remainder_bound hw hB hw₂ hw₁
  have h₁ := hv.norm.const_smul (1/2:ℝ)
  have h₂ := hr.norm.const_smul (3:ℝ)
  have hd := dominated hl (h₁.add h₂) (h.pointwise hw ha he)
  rw [← h.eq_lap hw] at hd
  have hh := hd.trans (add_le_add hF
    (eLpNorm_add_le h₁.1 h₂.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))))
  rw [eLpNorm_const_smul,eLpNorm_const_smul,eLpNorm_norm,eLpNorm_norm,
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at hh
  have hbound : eLpNorm T 2 volume ≤ ENNReal.ofReal
      (D + (1/2 * t + 3 * (27 * cutoffConstant * B))) := by
    rw [ENNReal.ofReal_add hD (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
      show ENNReal.ofReal t = _ from ENNReal.ofReal_toReal hv.2.ne]
    exact hh.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hr' _)))
  have ht' : t ≤ D + (1/2 * t + 3 * (27 * cutoffConstant * B)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  exact (ENNReal.le_ofReal_iff_toReal_le hv.2.ne (by positivity)).mpr (by
    change t ≤ _
    linarith)

end Cutoff
end Curvature.Harmonic.ExteriorChart
