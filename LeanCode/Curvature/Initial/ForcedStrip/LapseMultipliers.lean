import Curvature.Initial.ForcedStrip.LapseMultipliers.Energy
import Curvature.Initial.ForcedStrip.LapseMultipliers.Reciprocal

/-!
# Half-order lapse multipliers on the incoming angular strip

Lemma 49.15 (`st:initial-angular:lapse-multipliers`). The energy
and trace bounds hold at the same threshold in every direction.
A reciprocal power acts on each horizontal Sobolev class by the
distributional product, including at the two endpoint orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafLp stripLp componentsH components)
open Low (vectorSize)

namespace LapseMultipliers

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} (h : Datum T CL ε g k F)
    (w : Sphere) {s b : ℝ} {j : ℕ}

def constant (CL : ℝ) := 29*CL*(1+CL) + CL*(8+48*(12*(CL*29)))

include h

theorem vector_cost (hsmall : CL*ε ≤ 1/2) : Norms.upperCost 1 0 CL ε ≤ 12 := by
  have hc' : Norms.c CL ε ≤ 4 := by
    unfold Norms.c EntireGraph.M
    have ha := mul_nonneg (zero_le_one.trans h.ambient.constant) h.ambient.positive.le
    nlinarith
  have hf : Norms.factor CL ε ≤ 2 := by
    rw [Norms.factor,ENNReal.ofReal_rpow_of_pos (Norms.c_pos _ _)]
    rw [show (1/2:ℝ≥0∞).toReal = (1/2:ℝ) by norm_num,← Real.sqrt_eq_rpow,
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hc'⟩)
  have he : Norms.cost 1 0 = 6 := by
    norm_num [Norms.cost,Norms.count,Fintype.card_congr vectorIndex]
  rw [Norms.upperCost,he]
  exact (mul_le_mul_right hf _).trans (by norm_num)

theorem leaf_bound (hsmall : CL*ε ≤ 1/2) (hs : s ∈ times 2) :
    leafLp F g w s 2 (vectorSize g (p F g w)) ≤ 12*(ENNReal.ofReal CL*29) := by
  let V := vector ∘ p F g w
  have hp : Regular (F.S w) (p F g w) := (h.inverse.joint_dP_a h.ambient).restrict w
  have hv : Regular (F.S w) V := hp.post vector.contDiff
  have hu (i : Slot 1 0) : Continuous (F.pullScalar w (components V i) s) :=
    (Leaf.smooth_of_regular (hv.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff) s).pull_continuous hs
  have hh : componentsH F w s 0 (components V) ≤ ENNReal.ofReal CL*29 := by
    refine le_trans (b := componentsH F w s (1/2) (components V))
      (Finset.sum_le_sum fun i _ => Norms.lower_le (by norm_num) _) ?_
    have ht : componentsH F w s (1/2) (components V) ≤ F.traceNorm w V :=
      le_iSup₂_of_le s hs le_rfl
    refine (ht.trans (trace_bound h w hsmall)).trans (mul_le_mul_right ?_ _)
    exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (by linarith))
  have hc := vector_cost h hsmall
  rw [show vectorSize g (p F g w) = Norms.magnitude g V from
    funext fun x => (vector_length (h.ambient.data.positive x) _).symm]
  exact (Norms.tensor_comparison h.ambient hs (h.low.slope_bound w s hs) hu).1.trans
    (mul_le_mul' hc hh)

theorem coefficient_bound (hsmall : CL*ε ≤ 1/2) (hs : s ∈ times 2) (hj : j ∈ Icc 1 3) :
    Leaf.coefficient g F w s (coefficientField (reciprocal F g w j)) ≤
      8 + 48 * (12 * (ENNReal.ofReal CL * 29)) := by
  rw [scalar_coefficient h w hs (regular h w j)]
  refine add_le_add ?_ ?_
  · rw [leafLp,eLpNorm_exponent_top,show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun y => ?_)
    rw [Phase.pullScalar,Real.norm_eq_abs,abs_abs]
    exact (reciprocal_bound h w hsmall hj (F.mem w ⟨hs,trivial⟩)).1
  · rw [show (48:ℝ≥0∞) = ENNReal.ofReal 48 by norm_num]
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) 2)
      (mul_le_mul_right (leaf_bound h w hsmall hs) _)
    simp only [Phase.pullScalar,vectorSize,Real.norm_of_nonneg
      (show 0 ≤ Continuity.length _ _ from Real.sqrt_nonneg _)]
    exact (reciprocal_bound h w hsmall hj (F.mem w ⟨hs,trivial⟩)).2

theorem action (hsmall : CL*ε ≤ 1/2) (hs : s ∈ times 2) (hj : j ∈ Icc 1 3)
    (hb : |b| ≤ 1/2) :
    Nonempty (Action (constant CL) b (fun y => (F.pullScalar w (reciprocal F g w j) s y : ℂ))) := by
  have hc := coefficient_bound h w hsmall hs hj
  have hm : Leaf.SmoothRow F w s (coefficientField (reciprocal F g w j)) :=
    fun _ => Leaf.smooth_of_regular ((regular h w j).post Complex.ofRealCLM.contDiff) s
  obtain ⟨M⟩ := h.calculus.leaf.coefficient w s hs T.scalar T.scalar T.scalar plan b hb _
    hm (hc.trans_lt (by finiteness))
  have hCL : 0 < CL := zero_lt_one.trans_le h.ambient.constant
  refine action_of_map M ((mul_le_mul_right hc _).trans ?_)
  rw [constant,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ le_add_self
  simp only [ENNReal.ofReal_mul hCL.le,ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 8)
    (by positivity : (0:ℝ) ≤ 48 * (12 * (CL * 29))),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 48),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12),ENNReal.ofReal_ofNat]
  exact le_rfl

theorem trace_energy (hsmall : CL*ε ≤ 1/2) :
    stripLp F g w 2 (vectorSize g (p F g w)) +
      stripLp F g w 2 (F.vectorDLength g w (p F g w)) +
      F.traceNorm w (vector ∘ p F g w) ≤ ENNReal.ofReal (constant CL * ε) := by
  refine (add_le_add (energy h w hsmall) (trace_bound h w hsmall)).trans ?_
  have hCL : 0 < CL := zero_lt_one.trans_le h.ambient.constant
  have hε := h.ambient.positive
  refine le_trans (b := ENNReal.ofReal (29*CL*(1+CL)*ε)) ?_
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hε.le))
  rw [show 29*CL*(1+CL)*ε = 29*(CL*ε) + CL*(29*(CL*ε)) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul hCL.le,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 29),
    ENNReal.ofReal_ofNat,le_refl]

end LapseMultipliers

open LapseMultipliers

/-- Lemma 49.15. The order and leaf may be chosen after the
constants. `Action.components` gives the same estimate with the
sum of Cartesian component norms for every finite tensor type. -/
theorem lapse_multipliers (CL : ℝ) (hCL : 1 ≤ CL) :
    ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ {T : Types} {ε : ℝ} {g k : Field} {F : Phase}, Datum T CL ε g k F → ε ≤ ε₀ →
      ∀ w : Sphere,
        stripLp F g w 2 (vectorSize g (p F g w)) +
          stripLp F g w 2 (F.vectorDLength g w (p F g w)) +
          F.traceNorm w (vector ∘ p F g w) ≤ ENNReal.ofReal (C * ε) ∧
        ∀ s ∈ times 2, ∀ j ∈ Icc (1:ℕ) 3, ∀ b : ℝ, |b| ≤ 1/2 →
          Nonempty (Action C b (fun y => (F.pullScalar w (reciprocal F g w j) s y : ℂ))) := by
  have hc := zero_lt_one.trans_le hCL
  refine ⟨(2*CL)⁻¹,⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩,constant CL,
    by unfold constant; positivity,?_⟩
  intro T ε g k F h he w
  have hsmall : CL*ε ≤ 1/2 := by
    rw [← one_div,le_div_iff₀ (by positivity)] at he
    linarith
  exact ⟨trace_energy h w hsmall,fun _ hs _ hj _ hb => action h w hsmall hs hj hb⟩

end Curvature.Initial.ForcedStrip
