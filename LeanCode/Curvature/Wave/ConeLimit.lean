import Curvature.Analysis.CompactParameter
import Curvature.Wave.Cutoff
import Curvature.Wave.WeightedDefs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the source norm and the cutoff energy limit

Part 4, Proposition 18.8 (`sc:wave:finite-propagation`), part (1).
Rescale a moving open ball to the open unit ball and use continuity on
its compact closure. For the energy limit, restrict each integral to
the same spatial ball before applying dominated convergence. This avoids
any assumption on the representatives outside the given domain.
-/

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T R v s t : ℝ} {x₀ : Eucl d}
    {U F : Point d → Eucl q} {D : Set (Point d)}

/-- Affine substitution with the exact positive spatial Jacobian. -/
theorem integral_ball_rescale (x₀ : Eucl d) {r : ℝ} (hr : 0 < r) (g : Eucl d → ℝ) :
    (∫ x in ball x₀ r, g x) =
      ∫ y in ball (0 : Eucl d) 1, r ^ d * g (r • y + x₀) := by
  let Φ : Eucl d → Eucl d := fun y ↦ r • y + x₀
  have him : Φ '' ball 0 1 = ball x₀ r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_ball, dist_eq_norm, sub_zero] at hy
      rw [mem_ball, dist_eq_norm]
      simpa [Φ, norm_smul, abs_of_pos hr] using mul_lt_of_lt_one_right hr hy
    · intro hx
      rw [mem_ball, dist_eq_norm] at hx
      refine ⟨r⁻¹ • (x - x₀), ?_, by simp [Φ, smul_inv_smul₀ hr.ne']⟩
      rw [mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
      exact hx
  have hinj : InjOn Φ (ball 0 1) :=
    fun _ _ _ _ h ↦ smul_right_injective (Eucl d) hr.ne' (add_right_cancel h)
  let A := r • ContinuousLinearMap.id ℝ (Eucl d)
  have hA (y) (_ : y ∈ ball (0 : Eucl d) 1) : HasFDerivWithinAt Φ A (ball 0 1) y :=
    (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).add_const x₀).hasFDerivWithinAt
  have hdet : |A.det| = r ^ d := by
    change |LinearMap.det (r • (LinearMap.id : Eucl d →ₗ[ℝ] Eucl d))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr _)]
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_ball hA hinj]
  simp only [hdet, smul_eq_mul, Φ]

/-- On a positive-radius time prefix, the force size is continuous, also
at both endpoints. No continuity on the larger fixed cylinder is required. -/
theorem continuousOn_forceSize (hR : 0 < R) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) (hF : ContinuousOn F D)
    (ht : t ∈ Icc 0 T) (hr : 0 < R - v * t) :
    ContinuousOn (forceSize F R v x₀) (Icc 0 t) := by
  let r := fun s : ℝ ↦ R - v * s
  have hpos (s) (hs : s ∈ Icc 0 t) : 0 < r s :=
    (lt_min hR hr).trans_le ((min_le_right _ _).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hv) _))
  let Φ : Point d → Point d := fun p ↦ (p.1, r p.1 • p.2 + x₀)
  let K := closedBall (0 : Eucl d) 1
  have hΦ : MapsTo Φ (Icc 0 t ×ˢ K) D := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    apply hD
    refine ⟨⟨hs.1, hs.2.trans ht.2⟩, ?_⟩
    have hy' : ‖y‖ ≤ 1 := by simpa [K, mem_closedBall] using hy
    change ‖r s • y + x₀ - x₀‖ ≤ r s
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos _ hs)]
    exact mul_le_of_le_one_right (hpos _ hs).le hy'
  have hc : ContinuousOn (F ∘ Φ) (Icc 0 t ×ˢ K) :=
    hF.comp (by unfold Φ r; fun_prop) hΦ
  let G := fun s y ↦ r s ^ d * ‖F (s, r s • y + x₀)‖ ^ 2
  have hG : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ K) :=
    (show ContinuousOn (fun p : Point d ↦ r p.1 ^ d) _ from by unfold r; fun_prop).mul
      (hc.norm.pow 2)
  have hi := continuousOn_setIntegral_compact
    (μ := volume.restrict (ball (0 : Eucl d) 1)) (isCompact_closedBall _ _) hG
  apply hi.sqrt.congr
  intro s hs
  rw [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_right.mpr ball_subset_closedBall]
  exact congrArg Real.sqrt (integral_ball_rescale x₀ (hpos _ hs) (fun x ↦ ‖F (s,x)‖ ^ 2))

/-- The weighted integrals converge at each fixed time with positive
radius. On the boundary sphere the cutoffs vanish at every scale. -/
theorem tendsto_weightedEnergy (hS : S.RegularOn T D) (hU : Regular T D U)
    (hD : closedCone T R v x₀ ⊆ D) (hs : s ∈ Icc 0 T) (hr : 0 < R - v * s) :
    Tendsto (fun n ↦ S.weightedEnergy U (coneWeight n R v x₀) s) atTop
      (𝓝 (S.coneEnergy U R v x₀ s)) := by
  let B := ball x₀ (R - v * s)
  let e := fun x ↦ S.energy U (s, x)
  let w := fun n x ↦ coneWeight n R v x₀ (s, x)
  have he : ContinuousOn e (closedBall x₀ (R - v * s)) := by
    have hc : ContinuousOn (S.energy U) D :=
      continuousOn_const.mul (hU.cont.inner (hS.A₀_reg.cont.clm_apply hU.cont))
    exact hc.comp (f := fun x ↦ (s,x)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ hD (mem_closedCone_iff.mpr ⟨hs, hx⟩)
  have hi : Integrable e (volume.restrict B) :=
    (he.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hwe (n : ℕ) : S.weightedEnergy U (coneWeight n R v x₀) s =
      ∫ x in B, w n x * e x := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hzero : w n x = 0 := by
        by_contra hn
        exact hx (support_coneWeight_slice n R v x₀ s hr.le hn)
      exact (congrArg (· * e x) hzero).trans (zero_mul _)
  simp_rw [hwe]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖e x‖) ?_ hi.norm ?_ ?_
  · intro n
    have hw : Continuous (w n) :=
      (continuous_coneWeight n R v x₀).comp (continuous_const.prodMk continuous_id)
    exact hw.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · intro n
    refine .of_forall fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (coneWeight_nonneg n R v x₀ (s,x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (coneWeight_le_one n R v x₀ (s,x))
  · filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_ball)] with x hx
    have h := tendsto_coneWeight R v x₀ s x hr.le
    rw [indicator_of_mem hx] at h
    simpa only [one_mul] using h.mul_const (e x)

end Curvature.Wave
