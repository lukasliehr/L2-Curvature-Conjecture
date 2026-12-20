import Curvature.Wave.Rate.Pointwise
import Curvature.Wave.Rate.Integral
import Curvature.Wave.Cutoff

/-!
# Weighted energy inequality on a cone

The differential inequality of Proposition 18.8(1)
(`sc:wave:finite-propagation`). First restrict both whole-space integrals
to the open ball. Continuity on its compact closure justifies each
integral and Cauchy–Schwarz. In particular no representative of the
source is required to be measurable outside the system domain.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave.System

variable {d q : ℕ} {S : System d q} {T R v lam Λ C t : ℝ} {x₀ : Eucl d}
    {U F : Point d → Eucl q} {D : Set (Point d)} {w g : Point d → ℝ}

/-- Spatial restriction to the open ball, including the zero weight on the sphere. -/
theorem weightedEnergy_ball (S : System d q) (U : Point d → Eucl q)
    (hw0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → w (t, x) = 0) :
    S.weightedEnergy U w t = ∫ x in ball x₀ (R - v * t), w (t, x) * S.energy U (t, x) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [mem_ball, dist_eq_norm, not_lt] at hx
  rw [hw0 x hx, zero_mul]

theorem weightedRate_ball (S : System d q) (T : ℝ) (U F : Point d → Eucl q)
    (hw0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → w (t, x) = 0)
    (hg0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → g (t, x) = 0) :
    S.weightedRate T R v x₀ U F w g t =
      ∫ x in ball x₀ (R - v * t), S.weightedSource T R v x₀ U F w g (t, x) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [mem_ball, dist_eq_norm, not_lt] at hx
  simp only [weightedSource, hw0 x hx, hg0 x hx, zero_mul, sub_zero]

/-- The weighted differential inequality for any admissible spatial weight
and nonnegative derivative factor, at the selected time. -/
theorem weightedRate_le (hS : S.RegularOn T D) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hsp : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hC : 0 ≤ C) (hbound : ∀ p ∈ closedCone T R v x₀, ‖S.correction T p‖ ≤ C)
    (hF : ContinuousOn F D) (hU : Regular T D U)
    (ht : t ∈ Icc 0 T) (_hr : 0 < R - v * t)
    (hwc : Continuous (fun x => w (t, x))) (hw : ∀ x, w (t, x) ∈ Icc (0 : ℝ) 1)
    (hg : ∀ x, 0 ≤ g (t, x))
    (hw0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → w (t, x) = 0)
    (hg0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → g (t, x) = 0)
    (hi : Integrable (fun x => S.weightedSource T R v x₀ U F w g (t, x))) :
    S.weightedRate T R v x₀ U F w g t ≤
      2 * (lam⁻¹ * C) * S.weightedEnergy U w t +
      (Real.sqrt (2 / lam) * forceSize F R v x₀ t) * Real.sqrt (S.weightedEnergy U w t) := by
  let e (x : Eucl d) := w (t, x) * S.energy U (t, x)
  let r := R - v * t
  have hm : MapsTo (fun x => (t, x)) (closedBall x₀ r) D :=
    fun _ hx => hD (mem_closedCone_iff.mpr ⟨ht, hx⟩)
  have hc : ContinuousOn (fun x : Eucl d => (t, x)) (closedBall x₀ r) := by fun_prop
  have hfc : ContinuousOn (fun x => F (t, x)) (closedBall x₀ r) := hF.comp hc hm
  have he : ContinuousOn e (closedBall x₀ r) := by
    have hu := hU.cont.comp hc hm
    have ha := hS.A₀_reg.cont.comp hc hm
    exact hwc.continuousOn.mul (continuousOn_const.mul (hu.inner (ha.clm_apply hu)))
  have hie : IntegrableOn e (ball x₀ r) :=
    (he.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨hip, hp⟩ := integral_norm_mul_sqrt hfc he fun x _ =>
    weighted_energy_density_nonneg ht hl hco (fun y => (hw y).1) hw0 x
  rw [weightedRate_ball _ _ _ _ hw0 hg0, weightedEnergy_ball _ _ hw0]
  calc
    _ ≤ ∫ x in ball x₀ r, 2 * (lam⁻¹ * C) * e x +
        Real.sqrt (2 / lam) * (‖F (t, x)‖ * Real.sqrt (e x)) := by
      refine setIntegral_mono_on hi.integrableOn
        ((hie.const_mul _).add (hip.const_mul _)) measurableSet_ball ?_
      intro x hx
      have hm' : (t, x) ∈ closedCone T R v x₀ :=
        cone_subset_closedCone (mem_cone_iff.mpr ⟨ht, hx⟩)
      exact weightedSource_le (hco _ hm') hl (hsp _ hm') hm'.2 hC (hbound _ hm') (hw x) (hg x)
    _ ≤ _ := by
      rw [integral_add (hie.const_mul _) (hip.const_mul _), integral_const_mul,
        integral_const_mul, mul_assoc (Real.sqrt (2 / lam))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))

/-- The actual C¹ cutoff on any slice of positive radius. -/
theorem weightedRate_coneWeight_le (n : ℕ)
    (hS : S.RegularOn T D) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hsp : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hC : 0 ≤ C) (hbound : ∀ p ∈ closedCone T R v x₀, ‖S.correction T p‖ ≤ C)
    (hF : ContinuousOn F D) (hU : Regular T D U)
    (ht : t ∈ Icc 0 T) (hr : 0 < R - v * t)
    (hi : Integrable (fun x => S.weightedSource T R v x₀ U F
      (coneWeight n R v x₀) (coneWeightFactor n R v x₀) (t, x))) :
    S.weightedRate T R v x₀ U F (coneWeight n R v x₀) (coneWeightFactor n R v x₀) t ≤
      2 * (lam⁻¹ * C) * S.weightedEnergy U (coneWeight n R v x₀) t +
      (Real.sqrt (2 / lam) * forceSize F R v x₀ t) *
        Real.sqrt (S.weightedEnergy U (coneWeight n R v x₀) t) :=
  weightedRate_le hS hD hl hco hsp hC hbound hF hU ht hr
    ((continuous_coneWeight n R v x₀).comp (continuous_const.prodMk continuous_id))
    (fun _ => ⟨coneWeight_nonneg _ _ _ _ _, coneWeight_le_one _ _ _ _ _⟩)
    (fun _ => coneWeightFactor_nonneg _ _ _ _ _)
    (fun x => coneWeight_eq_zero n R v x₀ (p := (t, x)) hr.le)
    (fun x => coneWeightFactor_eq_zero n R v x₀ (p := (t, x)) hr.le) hi

theorem weightedEnergy_coneWeight_nonneg (n : ℕ) (ht : t ∈ Icc 0 T)
    (hr : 0 ≤ R - v * t) (hl : 0 < lam)
    (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p) :
    0 ≤ S.weightedEnergy U (coneWeight n R v x₀) t :=
  weightedEnergy_nonneg ht hl hco (fun _ => coneWeight_nonneg _ _ _ _ _)
    (fun x => coneWeight_eq_zero n R v x₀ (p := (t, x)) hr)

end Curvature.Wave.System
