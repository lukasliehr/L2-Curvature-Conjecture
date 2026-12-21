import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Weighted.EllipticBackground

/-!
# Ordered weighted elliptic norms

Part 3, `st:weighted-elliptic-a:norms`. The ordered norm uses the
same underlying a.e. classes as the multi-index norm. It counts
both orders of the mixed second derivatives. A zero-order space
has one weighted L² component.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted

open Sobolev Mixed


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {u v : X → E}

/-- Use the full ordered arrays, with the original radial weight. -/
abbrev ellipticNorm (s : ℕ) (δ : ℝ) (u : X → E) : ℝ≥0∞ :=
  orderedAt weight ⊤ s δ u

theorem ellipticNorm_zero (δ : ℝ) (u : X → E) :
    ellipticNorm 0 δ u = eLpNorm (powWeight (-δ - 3/2) u) 2 volume := by
  have he (t : ℝ) : eLpNorm (powWeight t (ordered ⊤ 0 u)) 2 volume =
      eLpNorm (powWeight t u) 2 volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by
      rw [powWeight_norm,powWeight_norm,ordered_zero_norm])
  rw [ellipticNorm,orderedAt,Fin.sum_univ_one,vol_top,one_div,
    ← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero]
  norm_num
  exact he _

private theorem ordered_zero_eq (u : X → E) (t : ℝ) :
    eLpNorm (powWeight t (ordered ⊤ 0 u)) 2 volume = eLpNorm (powWeight t u) 2 volume :=
  eLpNorm_congr_norm_ae (.of_forall fun x => by
    rw [powWeight_norm,powWeight_norm,ordered_zero_norm])

theorem ellipticNorm_one_sq (δ : ℝ) (u : X → E) :
    ellipticNorm 1 δ u ^ 2 = eLpNorm (powWeight (-δ - 3/2) u) 2 volume ^ 2 +
      eLpNorm (powWeight (-δ - 1/2) (gradient ⊤ u)) 2 volume ^ 2 := by
  rw [ellipticNorm,orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero,
    Fin.sum_univ_two,vol_top,← ordered_zero_eq u,weighted_gradient_eq_ordered]
  norm_num [show (1:ℝ)-δ-3/2 = -δ-1/2 by ring]
  rfl

theorem ellipticNorm_two_sq (δ : ℝ) (u : X → E) :
    ellipticNorm 2 δ u ^ 2 = eLpNorm (powWeight (-δ - 3/2) u) 2 volume ^ 2 +
      eLpNorm (powWeight (-δ - 1/2) (gradient ⊤ u)) 2 volume ^ 2 +
      eLpNorm (powWeight (1/2 - δ) (hessian ⊤ u)) 2 volume ^ 2 := by
  have he (t : ℝ) : eLpNorm (powWeight t (hessian ⊤ u)) 2 volume =
      eLpNorm (powWeight t (ordered ⊤ 2 u)) 2 volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by
      rw [powWeight_norm,powWeight_norm,hessian_eq_ordered])
  rw [ellipticNorm,orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero,
    Fin.sum_univ_three,vol_top,← ordered_zero_eq u,weighted_gradient_eq_ordered,he]
  norm_num [show (1:ℝ)-δ-3/2 = -δ-1/2 by ring,show (2:ℝ)-δ-3/2 = 1/2-δ by ring]
  rfl

theorem central_sq (u : X → E) :
    ellipticNorm 2 (-1/2) u ^ 2 = eLpNorm (radialQuotient u) 2 volume ^ 2 +
      eLpNorm (gradient ⊤ u) 2 volume ^ 2 +
      eLpNorm (weight • hessian ⊤ u) 2 volume ^ 2 := by
  rw [ordered_two_sq]
  have h₁ : eLpNorm (ordered ⊤ 1 u) 2 volume = eLpNorm (gradient ⊤ u) 2 volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => (gradient_eq_ordered _ _ _).symm)
  have h₂ : eLpNorm (fun x => weight x • ordered ⊤ 2 u x) 2 volume =
      eLpNorm (weight • hessian ⊤ u) 2 volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by
      change ‖weight x • ordered ⊤ 2 u x‖ = ‖weight x • hessian ⊤ u x‖
      rw [norm_smul,norm_smul,hessian_eq_ordered])
  rw [h₁,h₂]
  rfl

theorem source_norm (f : X → E) :
    weightedNorm ⊤ 0 (-5/2) f = eLpNorm (weight • f) 2 volume := by
  rw [weightedNorm_zero,vol_top]
  simp [factor,exponent]
  norm_num
  rfl

theorem source_ordered (f : X → E) :
    ellipticNorm 0 (-5/2) f = eLpNorm (weight • f) 2 volume := by
  rw [ellipticNorm_zero]
  unfold powWeight
  norm_num
  rfl

variable [CompleteSpace E]

theorem mem_source : MemL2Weight ⊤ (-5/2) u ↔ MemLp (weight • u) 2 volume := by
  rw [memL2Weight_iff,vol_top]
  norm_num [factor,exponent]
  rfl

theorem mem_elliptic_iff :
    MemWeighted ⊤ s δ u ↔ LocalSobolev ⊤ s u ∧ ellipticNorm s δ u < ⊤ := by
  constructor
  · intro hu
    exact ⟨hu.1,(ordered_weight_comparison hu.1 δ).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  · rintro ⟨hu,h⟩
    exact ⟨hu,(ordered_weight_comparison hu δ).1.trans_lt h⟩

theorem mem_central :
    MemWeighted ⊤ 2 (-1/2) u ↔ LocalSobolev ⊤ 2 u ∧ MemLp (radialQuotient u) 2 volume ∧
      MemLp (gradient ⊤ u) 2 volume ∧ MemLp (weight • hessian ⊤ u) 2 volume := by
  rw [mem_elliptic_iff]
  refine and_congr_right fun hu => ?_
  have h₀ : AEStronglyMeasurable (radialQuotient u) volume := by
    rw [← vol_top]
    exact ((weight_smooth.continuous.inv₀ (fun x => (weight_pos x).ne')).aestronglyMeasurable.smul
      hu.localL2.aestronglyMeasurable)
  have h₁ := (hu.of_le (by decide : 1 ≤ 2)).gradient_local.aestronglyMeasurable
  have h₂ := hu.hessian_local.aestronglyMeasurable
  rw [vol_top] at h₁ h₂
  have h₃ : AEStronglyMeasurable (weight • hessian ⊤ u) volume :=
    weight_smooth.continuous.aestronglyMeasurable.smul h₂
  have he (a : ℝ≥0∞) : a < ⊤ ↔ a ^ 2 < ⊤ := by simp
  rw [he (ellipticNorm _ _ _),central_sq]
  simp only [MemLp,h₀,h₁,h₃,true_and,ENNReal.add_lt_top,ENNReal.pow_lt_top_iff,
    OfNat.ofNat_ne_zero,and_assoc]
  tauto

theorem LocalSobolev.ellipticNorm_congr (hu : LocalSobolev ⊤ s u)
    (he : u =ᵐ[volume] v) : ellipticNorm s δ u = ellipticNorm s δ v := by
  have h : u =ᵐ[vol ⊤] v := by rwa [vol_top]
  unfold ellipticNorm orderedAt
  apply congrArg (fun z : ℝ≥0∞ => z ^ (1/2:ℝ))
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (eLpNorm_congr_ae ?_)
  have ha (σ : StringIndex i.val) := hu.derivative_congr h
    ⟨multiplicity σ,mem_indices.mpr ((degree_multiplicity σ).trans_le (Nat.le_of_lt_succ i.isLt))⟩
  filter_upwards [ae_all_iff.mpr ha] with x hx
  have hz : ordered ⊤ i.val u x = ordered ⊤ i.val v x := PiLp.ext fun σ => hx σ
  rw [hz]

end Curvature.Weighted
