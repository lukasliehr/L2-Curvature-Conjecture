import Curvature.Einstein.State.Difference.Gradient
import Curvature.Einstein.State.Difference.Holder

/-!
# Uniform difference estimate before choosing the common time

Step 1 of `st:fd029-3:iteration-bounds`. The two background metrics
share only their initial value. The coefficient bounds come from the
outer region and the only path bounds are on the three states. The
same constant works at all times and on every admissible time interval.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State A₀)
open Weighted (MemSobolev unweightedNorm euclideanConstant euclideanConstant_finite)
open Sobolev (S₃ axis)

namespace Difference

def cost (M H : ℝ) : ℝ≥0∞ :=
  let N := euclideanConstant * ENNReal.ofReal H
  ENNReal.ofReal M * ((N+N) + ENNReal.ofReal S₃ * (N*N + 3*N))

theorem cost_finite (M H : ℝ) : cost M H < ⊤ := by
  have hc := euclideanConstant_finite
  unfold cost
  finiteness

variable {L K : Region} {M H T t : ℝ} {G G' : Field E} {V V' Y' : Field State}

local notation "I" => Icc (-T) T

/-- The normalized source before multiplication by the time matrix. -/
theorem normalized (hM : Bounds L M) (h : SmoothPath K L T G V) (h' : SmoothPath K L T G' V')
    (hi : G 0 = G' 0) (hy : Curve I ⊤ Y') (ht : t ∈ I)
    (hu : size 2 (V t) ≤ H) (hv : size 2 (V' t) ≤ H) (hw : size 2 (Y' t) ≤ H) :
    eLpNorm (difference G G' V V' Y' t) 2 volume ≤
      cost M H * ENNReal.ofReal (size 0 (V t - V' t)) := by
  let D := fun j => spatial Y' j t
  let W := fun x => majorant (G t x) (G' t x) (V t x) (V' t x) (fun j => D j x)
  have he (x) : ‖difference G G' V V' Y' t x‖ ≤ M * ‖W x‖ := by
    rw [Real.norm_of_nonneg (show 0 ≤ W x from majorant_nonneg _ _ _ _ _)]
    exact hM.pointwise (h.values t ht x) (h'.values t ht x) (V t x) (V' t x) (fun j => D j x)
  have hD (j) : Continuous (D j) :=
    ((hy.smooth ht).continuous_fderiv (by simp)).clm_apply continuous_const
  have hV : MemSobolev ⊤ 0 (V t - V' t) :=
    (h.state.memSobolev 0 ht).sub (h'.state.memSobolev 0 ht)
  have hδ : eLpNorm (V t - V' t) 2 volume ≤ ENNReal.ofReal (size 0 (V t - V' t)) := by
    rw [size,ENNReal.ofReal_toReal hV.2.ne,← Weighted.vol_top]
    exact Weighted.value_le_unweightedNorm _ _ _
  have hx := (metric_difference_six h.toStatePath h'.toStatePath hi ht).2.trans
    (mul_le_mul_right hδ _)
  have hf := holder (h.toStatePath.smooth_space ht).continuous
    (h'.toStatePath.smooth_space ht).continuous (h.state.continuous _ ht)
    (h'.state.continuous _ ht) hD (state_norms h.smooth ht hu).1 (state_norms h'.smooth ht hv).1
    (state_norms h'.smooth ht hv).2.1 (state_norms hy ht hw).2.2 hδ hx
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall he) 2).trans
    ((mul_le_mul_right hf _).trans_eq ?_)
  rw [← mul_assoc]
  rfl

theorem symmetric (hM : Bounds L M) (h : SmoothPath K L T G V) (h' : SmoothPath K L T G' V')
    (hi : G 0 = G' 0) (hy : Curve I ⊤ Y') (ht : t ∈ I)
    (hu : size 2 (V t) ≤ H) (hv : size 2 (V' t) ≤ H) (hw : size 2 (Y' t) ≤ H) :
    eLpNorm (fun x => A₀ (G t x) (difference G G' V V' Y' t x)) 2 volume ≤
      ENNReal.ofReal M * cost M H * ENNReal.ofReal (size 0 (V t - V' t)) := by
  have he (x) : ‖A₀ (G t x) (difference G G' V V' Y' t x)‖ ≤ M * ‖difference G G' V V' Y' t x‖ :=
    (A₀ (G t x)).le_of_opNorm_le (hM.a _ (h.values t ht x)) _
  rw [mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall he) 2).trans
    (mul_le_mul_right (normalized hM h h' hi hy ht hu hv hw) _)

end Difference

/-- The constant is chosen independently of T and the two paths. -/
theorem difference_bound (L : Region) {H : ℝ} (_hH : 1 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Region} {T : ℝ} {G G' : Field E} {V V' Y' : Field State},
      SmoothPath K L T G V → SmoothPath K L T G' V' → G 0 = G' 0 →
      Curve (Icc (-T) T) ⊤ Y' → ∀ t ∈ Icc (-T) T,
        size 2 (V t) ≤ H → size 2 (V' t) ≤ H → size 2 (Y' t) ≤ H →
        eLpNorm (fun x => A₀ (G t x) (difference G G' V V' Y' t x)) 2 volume ≤
          ENNReal.ofReal (C * size 0 (V t - V' t)) := by
  obtain ⟨M,hM⟩ := Difference.bounds L
  let A := ENNReal.ofReal M * Difference.cost M H
  have ha : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Difference.cost_finite _ _)
  refine ⟨max 1 A.toReal,le_max_left _ _,?_⟩
  intro K T G G' V V' Y' h h' hi hy t ht hu hv hw
  rw [ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left _ _))]
  exact (Difference.symmetric hM h h' hi hy ht hu hv hw).trans
    (mul_le_mul_left ((ENNReal.ofReal_toReal ha.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))) _)

end Curvature.Einstein.Iteration
