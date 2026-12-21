import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# The vector power in the interpolation estimate

For `sc:paracont:gn`, the auxiliary power has exponent q = p-2 > 0.
The derivative at the origin follows directly from the difference
quotient. The operator bound controls continuity there.
-/

open Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.GN

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {q : ℝ}

def power (q : ℝ) (z : V) : V := ‖z‖ ^ q • z

theorem norm_power (q : ℝ) (z : V) : ‖power q z‖ = ‖z‖ ^ q * ‖z‖ := by
  rw [power,norm_smul,Real.norm_of_nonneg (by positivity)]

omit [InnerProductSpace ℝ V] in
private theorem limit_power (hq : 0 < q) :
    Tendsto (fun z : V => ‖z‖ ^ q) (𝓝 0) (𝓝 0) := by
  simpa [hq.ne'] using
    ((continuous_id.norm.rpow_const (fun _ => Or.inr hq.le)).tendsto (0 : V))

theorem power_origin (hq : 0 < q) : HasFDerivAt (power q : V → V) (0 : V →L[ℝ] V) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  refine (limit_power hq).congr' (.of_forall fun z => ?_)
  simp only [sub_zero,zero_apply,norm_power,show power q (0:V) = 0 by simp [power]]
  by_cases hz : z = 0
  · simp [hz,hq.ne']
  · field_simp [norm_ne_zero_iff.mpr hz]

private theorem norm_partial {z : V} (hz : z ≠ 0) (q : ℝ) :
    HasFDerivAt (fun x : V => ‖x‖ ^ q) ((q * ‖z‖ ^ (q-2)) • innerSL ℝ z) z := by
  convert! (hasStrictFDerivAt_norm_sq z).hasFDerivAt.rpow_const (p := q/2)
    (by simp [hz]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem power_deriv {z : V} (hz : z ≠ 0) (q : ℝ) (v : V) :
    fderiv ℝ (power q) z v =
      ‖z‖ ^ q • v + ((q * ‖z‖ ^ (q-2)) * ⟪z,v⟫) • z := by
  exact DFunLike.congr_fun ((norm_partial hz q).smul (hasFDerivAt_id z)).fderiv v

theorem power_bound (hq : 0 < q) (z : V) :
    ‖fderiv ℝ (power q) z‖ ≤ (q+1) * ‖z‖ ^ q := by
  by_cases hz : z = 0
  · rw [hz,(power_origin hq).fderiv,norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : ‖z‖ ^ (q-2) * ‖z‖ ^ (2:ℕ) = ‖z‖ ^ q := by
    rw [← Real.rpow_two,← Real.rpow_add (norm_pos_iff.mpr hz),sub_add_cancel]
  rw [power_deriv hz]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ q),
    Real.norm_of_nonneg (by positivity : 0 ≤ q * ‖z‖ ^ (q-2))]
  calc
    _ ≤ ‖z‖ ^ q * ‖v‖ + q * ‖z‖ ^ (q-2) * (‖z‖ * ‖v‖) * ‖z‖ := by
      gcongr
      exact norm_inner_le_norm z v
    _ = ‖z‖ ^ q * ‖v‖ + q * (‖z‖ ^ (q-2) * ‖z‖ ^ (2:ℕ)) * ‖v‖ := by ring
    _ = _ := by rw [h]; ring

theorem power_smooth (hq : 0 < q) : ContDiff ℝ 1 (power q : V → V) := by
  have hoff {z : V} (hz : z ≠ 0) : ContDiffAt ℝ 1 (power q) z :=
    ((contDiffAt_norm ℝ hz).rpow_const_of_ne (p := q) (norm_ne_zero_iff.mpr hz)).smul
      contDiffAt_id
  rw [contDiff_one_iff_fderiv,continuous_iff_continuousAt]
  constructor
  · intro z
    by_cases hz : z = 0
    · exact hz.symm ▸ (power_origin hq).differentiableAt
    · exact (hoff hz).differentiableAt one_ne_zero
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt,(power_origin hq).fderiv,tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun z => norm_nonneg _) (power_bound hq)
    simpa only [mul_zero] using (limit_power (V := V) hq).const_mul (q+1)
  · exact (hoff hz).continuousAt_fderiv one_ne_zero

end Curvature.Parabolic.Continuation.GN
