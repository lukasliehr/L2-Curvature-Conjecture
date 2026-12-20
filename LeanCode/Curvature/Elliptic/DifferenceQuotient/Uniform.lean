import Curvature.Elliptic.DifferenceQuotient.CommRow

/-!
# A uniform L² bound for the differentiated commutator

Step 1 of `st:cz-b:difference-quotient`. The bound only uses the
first derivative on the common compact neighbourhood. It does not
enter the constant in the final Hessian estimate.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)

theorem commRow_bound {L : ℝ} (hL : 0 ≤ L) (hq : ContDiffOn ℝ ∞ q Ω)
    (hA : IsCompact A) (hs : A ⊆ Ω) (hb : ∀ z ∈ A, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖)
    (hg : MemLp G 2 (volume.restrict A)) (n : ℕ)
    (hx : closedBall x (ε n * ρ.radius) ⊆ A) (i : Fin d) :
    ‖commRow ρ (hε n) A q G i x‖ ≤
      L * average (majorant (ρ.dilate (hε n))) (fun y => ‖A.indicator G y‖) x := by
  let σ := ρ.dilate (hε n)
  have hi := ((memLp_indicator_iff_restrict hA.measurableSet).mpr hg).norm.locallyIntegrable
    (by norm_num)
  have hk : Integrable (fun y => majorant σ (x-y) * ‖A.indicator G y‖) volume :=
    hi.integrable_smul_left_of_hasCompactSupport (μ := volume)
      ((majorant_continuous σ).comp (Homeomorph.subLeft x).continuous)
      ((majorant_compact σ).comp_homeomorph (Homeomorph.subLeft x))
  rw [commRow_integral ρ (hε n) hq hA hs hg (hs (hx (mem_closedBall_self σ.pos.le))),
    average, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hk.const_mul L)
    (.of_forall fun y => interaction_bound σ hL hq hs hb hx i y (A.indicator G y))

theorem commutator_sum (A : Set (Domain d)) (q : Domain d → Coefficient d)
    (G : Domain d → Domain d) (n : ℕ) (x : Domain d) :
    commutator ρ hε A q G n x = ∑ i, commRow ρ (hε n) A q G i x i := by
  rw [commutator, Pi.sub_apply, divergence, divergence, ← Finset.sum_sub_distrib]
  rfl

theorem commutator_bound {L : ℝ} (hL : 0 ≤ L) (hq : ContDiffOn ℝ ∞ q Ω)
    (hK : IsCompact K) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hb : ∀ z ∈ A, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖)
    (hg : MemLp G 2 (volume.restrict A)) (n : ℕ)
    (hk : ∀ x ∈ K, closedBall x (ε n * ρ.radius) ⊆ A) :
    eLpNorm (commutator ρ hε A q G n) 2 (volume.restrict K) ≤
      (ENNReal.ofReal (d * L) * eLpNorm (majorant ρ) 1 volume) *
        eLpNorm G 2 (volume.restrict A) := by
  let σ := ρ.dilate (hε n)
  let W := fun y => ‖A.indicator G y‖
  let T := average (majorant σ) W
  have he : ∀ᵐ x ∂volume.restrict K, ‖commutator ρ hε A q G n x‖ ≤ (d * L) * ‖T x‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [commutator_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, L * T x := Finset.sum_le_sum fun i _ =>
        (PiLp.norm_apply_le _ _).trans (commRow_bound ρ hε hL hq hA hs hb hg n (hk x hx) i)
      _ = (d * L) * T x := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have ht := average_bound (majorant_integrable σ)
    ((memLp_indicator_iff_restrict hA.measurableSet).mpr hg).norm
  rw [eLpNorm_norm, eLpNorm_indicator_eq_eLpNorm_restrict hA.measurableSet,
    show eLpNorm (majorant σ) 1 volume = _ from majorant_mass ρ (hε n)] at ht
  rw [mul_assoc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans ?_
  exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ht) _

end Curvature.Elliptic.DifferenceQuotient
