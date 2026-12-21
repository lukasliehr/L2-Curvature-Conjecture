import Curvature.Einstein.EndWaves.Transfer.Residual
import Curvature.Einstein.EndWaves.Transfer.Control

/-!
# L² bound for the weighted source

For Lemma 27.40 one copy of the state carries the multiplier in
the cubic product. Its L⁶ norm is controlled by differentiating
the product and applying the homogeneous inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis Hs S₃)
open Iteration (Domain size)
open Reduction (State)

def coefficient (C L : ℝ) :=
  factor C * (Weighted.C₂.toReal * L + S₃ * ((Weighted.euclideanConstant.toReal * L)^2)) + 3*C

variable {Λ C L T t : ℝ} {g : X → Sym 4} {p : Domain → ℝ}

theorem coefficient_nonneg (hC : 0 ≤ C) (hL : 0 ≤ L) : 0 ≤ coefficient C L := by
  have := Sobolev.S₃_pos
  unfold coefficient factor
  positivity

namespace Window
variable (h : Window Λ L T g) (hp : Cutoff p)
local notation "I" => Icc (-T) T
include h

theorem state_two (ht : t ∈ I) : MemLp (stateRow g t) 2 :=
  (Lp.memLp _).ae_eq (h.represents t ht)

theorem state_six (ht : t ∈ I) : Bound 6 (stateRow g t) (Weighted.euclideanConstant.toReal * L) ∧
    Bound 3 (stateRow g t) (Weighted.euclideanConstant.toReal * L) := by
  have hm := h.state_mem ht
  exact Bound.six_three (hm.lower_order (by norm_num)) ((ENNReal.toReal_mono hm.2.ne
    (Extension.Classical.Boundary.unweighted_mono _ _ (by norm_num : 1 ≤ (2:ℕ)))).trans
      (h.bound t ht))

include hp

theorem weighted_six (ht : t ∈ I) :
    Bound 6 (p • stateRow g t) (S₃ * (Z p g t + error p g t)) := by
  have hu := h.state_two ht
  obtain ⟨B,hB⟩ := hp.bounded
  have hm : MemLp (p • stateRow g t) 2 := by
    refine hu.of_le_mul (c := B) (hp.smooth.continuous.aestronglyMeasurable.smul hu.1)
      (Eventually.of_forall fun x => ?_)
    rw [Pi.smul_apply',norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have he : Bound 2 (speed p • pair g t) (error p g t) := Bound.exact_norm (h.error_mem hp ht)
  let d := Weights.productTerm p (stateRow g t)
  have hc : Continuous d := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => State)).comp
    (continuous_pi fun j => ((hp.smooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).smul (h.state_smooth ht).continuous)
  have hd : Bound 2 d (error p g t) := by
    refine he.dominate hc.aestronglyMeasurable fun x => ?_
    rw [Weights.productTerm_norm,Pi.smul_apply',norm_smul,
      speed,norm_norm]
    exact mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ (pair g t x)) (norm_nonneg _)
  have hz : Bound 2 (p • gradient g t) (Z p g t) := Bound.exact_norm (h.weighted_mem hp ht)
  have hy := hz.add hd (by norm_num)
  have hw : Sobolev.HasWeakGradient ⊤ (p • stateRow g t) (p • gradient g t + d) :=
    (classical_weak ((h.state_smooth ht).of_le (by simp))).mul_cutoff hp.smooth.contDiffOn
  obtain ⟨h₆,h₃,_⟩ := Sobolev.Homogeneous.h1_l6 ℝ (G := p • gradient g t + d) hm hw.2
    (fun j => hy.mem.eval_piLp j)
  refine ⟨h₆,?_⟩
  have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.mem.2.ne) h₃
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal Sobolev.S₃_pos.le] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hy.le Sobolev.S₃_pos.le)

theorem residual_bound (hc : Cost Λ C) (ht : t ∈ I) (i : Fin 3) :
    (eLpNorm (residual p g i t) 2 volume).toReal ≤ coefficient C L * (Z p g t + error p g t) := by
  have hC := hc.nonneg
  have hL := zero_le_one.trans h.cap
  have hf : 0 ≤ factor C := by unfold factor; positivity
  haveI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hz : Bound 2 (p • gradient g t) (Z p g t) := Bound.exact_norm (h.weighted_mem hp ht)
  have he : Bound 2 (speed p • pair g t) (error p g t) := Bound.exact_norm (h.error_mem hp ht)
  have hw := (h.state_six ht).1.norm
  let M := Z p g t + error p g t
  have ha := (hz.norm.mono (show Z p g t ≤ M from le_add_of_nonneg_right he.nonneg)).scale
    (mul_nonneg (ENNReal.toReal_nonneg (a := Weighted.C₂)) hL)
  have hb := (h.weighted_six hp ht).norm.mul (hw.mul hw 3) 2
  have hd := ((ha.add hb (by norm_num)).scale hf).add
    ((he.norm.mono (show error p g t ≤ M from le_add_of_nonneg_left hz.nonneg)).scale
      (show 0 ≤ 3*C by positivity)) (by norm_num)
  refine (hd.estimate (g := residual p g i t) ?_).trans_eq ?_
  · intro x
    refine (h.residual_le hp hc ht x i).trans (le_trans ?_ (Real.le_norm_self _))
    rw [sq]
    exact le_rfl
  · unfold coefficient M
    ring

theorem force_bound (hc : Cost Λ C) (ht : t ∈ I) :
    forceSize p g t ≤ 3 * coefficient C L * (Z p g t + error p g t) := by
  unfold forceSize Iteration.familySize
  refine (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg⟩).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    h.residual_bound hp hc ht i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Window
end Curvature.Einstein.EndWaves.Transfer
