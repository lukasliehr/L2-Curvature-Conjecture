import Curvature.Weighted.Multiplier
import Curvature.Measure.Mollifier.Weak

/-!
# Weighted bounds for derivatives of a fixed cutoff

For `st:fd203-3:cut` every positive-order derivative vanishes
where the scalar cutoff is constant. The weighted coefficients
therefore have finite supremum at every prescribed finite order.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.WaveAtlas.CutoffEstimates

open Weighted
open Sobolev (axis)
open Mixed (derivs subindices mem_subindices binomial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : X → ℝ} {V : Region} {f k : X → E}
    {α β : Weighted.Index} {s j : ℕ}


def size (χ : X → ℝ) (j : ℕ) := Multiplier.size ⊤ (j+1) χ

private theorem constant_direction (a : ℝ) (L : List X) :
    Sobolev.directional L (fun _ => a) = fun _ => if L = [] then a else 0 := by
  induction L with
  | nil => simp [Sobolev.directional]
  | cons v L ih =>
    rw [Sobolev.directional,ih]
    simp

theorem vanishing {x : X} {a : ℝ} (he : χ =ᶠ[𝓝 x] fun _ => a)
    (hα : 0 < degree α) : derivs axis α χ x = 0 := by
  rw [Mixed.derivs_axis,(Sobolev.directional_congr he _).eq_of_nhds,constant_direction]
  have h : Sobolev.coordinateDirections α ≠ [] := by
    intro hz
    have hh := Sobolev.coordinateDirections_length α
    rw [hz] at hh
    exact hα.ne (show 0 = degree α from hh)
  rw [if_neg h]

theorem size_finite (hχ : ContDiff ℝ ∞ χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1) {R : ℝ}
    (hc : ∃ c : ℝ, ∀ x : X, R+3 < ‖x‖ → χ x = c) (j : ℕ) : size χ j < ⊤ := by
  obtain ⟨c,hc⟩ := hc
  have he (α : Weighted.Index) :
      MemLp (Multiplier.coefficient χ α) ⊤ (vol ⊤) := by
    have hd : Continuous (Multiplier.coefficient χ α) := by
      have hh := (Mixed.smooth_derivs axis hχ.contDiffOn isOpen_univ α).continuousOn
      exact (weight_smooth.continuous.pow _).mul (continuousOn_univ.mp hh)
    by_cases h : α = 0
    · subst α
      refine memLp_top_of_bound hd.aestronglyMeasurable 1 (.of_forall fun x => ?_)
      simpa only [Multiplier.coefficient,degree_zero,pow_zero,one_mul,Mixed.derivs_zero,
        Real.norm_of_nonneg (hb x).1] using (hb x).2
    have hk : HasCompactSupport (Multiplier.coefficient χ α) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (R+3))
      intro x hx
      rw [mem_closedBall,dist_zero_right]
      by_contra! hR
      have hh : χ =ᶠ[𝓝 x] fun _ => c :=
        ((isOpen_lt continuous_const continuous_norm).eventually_mem hR).mono fun y hy => hc y hy
      exact hx (by rw [Multiplier.coefficient,vanishing hh
        (Nat.pos_of_ne_zero (mt degree_eq_zero.mp h)),mul_zero])
    exact hd.memLp_of_hasCompactSupport hk
  let a := fun α : JetIndex (j+1) => eLpNorm (Multiplier.coefficient χ α.val) ⊤ (vol ⊤)
  refine lt_of_le_of_lt (b := ∑ α, a α) (iSup_le (fun α => ?_))
    (ENNReal.sum_lt_top.mpr fun α _ => (he α.val).2)
  exact Finset.single_le_sum (f := a) (fun _ _ => zero_le) (Finset.mem_univ _)

theorem size_le (χ : X → ℝ) (V : Region) (hs : s ≤ j+1) :
    Multiplier.size V s χ ≤ size χ j := by
  refine iSup_le (fun α => le_trans ?_
    (le_iSup (fun b : JetIndex (j+1) => eLpNorm (Multiplier.coefficient χ b.val) ⊤ (vol ⊤))
      ⟨α.val,mem_indices.mpr ((mem_indices.mp α.property).trans hs)⟩))
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl)

end Curvature.WaveAtlas.CutoffEstimates
