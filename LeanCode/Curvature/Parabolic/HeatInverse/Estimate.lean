import Curvature.Parabolic.HeatInverse.Projections

/-!
# The unshifted heat estimate

In `sc:parabolic:heat-inverse`, the velocity and the image of the lift under the negative Laplacian
each have norm at most the forcing size. The path costs at most three
times that size and the lift at most five times that size.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Parabolic.HeatInverse.Model
open Energy (μ Times path velocity)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X} (M : Model i j A)
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {hT : 0 < T} (u : Energy.zero hT i j)

include M

theorem velocity_bound : ‖velocity u.val‖ ≤ ‖forcing u A‖ :=
  le_of_tendsto (M.projection_tendsto hT (velocity u.val)).norm
    (.of_forall fun n => (M.projected_bounds u n).1)

theorem applied_bound : ‖applied u A‖ ≤ ‖forcing u A‖ :=
  le_of_tendsto (M.projection_tendsto hT (applied u A)).norm
    (.of_forall fun n => (M.projected_bounds u n).2.1)

theorem base_bound (ht : T ≤ 4) (t : Times T) :
    ‖i (path u.val t)‖ ≤ 2 * ‖forcing u A‖ := by
  refine ((zero_trace u).2 t).trans
    (mul_le_mul ?_ (M.velocity_bound u) (norm_nonneg _) (by norm_num))
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

theorem path_bound (ht : T ≤ 4) : ‖path u.val‖ ≤ 3 * ‖forcing u A‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  let x := i (path u.val t)
  refine le_of_tendsto (M.middle (path u.val t)).norm (.of_forall fun n => ?_)
  have hv := (M.contract n x).trans (M.base_bound u ht t)
  have he := (M.projected_bounds u n).2.2 t
  rw [M.trace_apply,M.B_project] at he
  change ‖j (M.L n x)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.first_band]
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2) he).trans (by
    nlinarith only [sq_nonneg ‖forcing u A‖])

theorem lift_base (ht : T ≤ 4) :
    ‖(i.comp j).compLpL 2 (μ T) (Energy.lift u.val)‖ ≤ 4 * ‖forcing u A‖ := by
  let f := (i.comp j).compLpL 2 (μ T) (Energy.lift u.val)
  have hb : ∀ᵐ r ∂μ T, ‖f r‖ ≤ 2 * ‖forcing u A‖ := by
    filter_upwards [(i.comp j).coeFn_compLpL (Energy.lift u.val),Energy.compatibility u.val,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr h hr'
    let t : Times T := ⟨r,Ioo_subset_Icc_self hr'⟩
    change f r = _ at hr
    rw [hr,ContinuousLinearMap.comp_apply,h t.property]
    exact M.base_bound u ht t
  have he := eLpNorm_le_of_ae_bound (p := 2) hb
  rw [mass,ENNReal.toReal_ofNat,← one_div,ENNReal.ofReal_rpow_of_pos hT,
    ← Real.sqrt_eq_rpow,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at he
  rw [Lp.norm_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) he).trans ?_
  have hs : √T ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2 * ‖forcing u A‖)).trans_eq (by ring)

omit M [CompleteSpace X] in
theorem lift_formula (h : ∀ z, ‖z‖ = ‖i (j z) + A z‖) :
    ‖Energy.lift u.val‖ = ‖(i.comp j).compLpL 2 (μ T) (Energy.lift u.val) + applied u A‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [Lp.coeFn_add ((i.comp j).compLpL 2 (μ T) (Energy.lift u.val)) (applied u A),
    (i.comp j).coeFn_compLpL (Energy.lift u.val),A.coeFn_compLpL (Energy.lift u.val)] with r hr h₁ h₂
  rw [hr,Pi.add_apply,applied,h₁,h₂]
  exact h _

theorem lift_bound (ht : T ≤ 4) : ‖Energy.lift u.val‖ ≤ 5 * ‖forcing u A‖ := by
  rw [lift_formula u M.second]
  exact (norm_add_le ..).trans ((add_le_add (M.lift_base u ht) (M.applied_bound u)).trans_eq
    (by ring))

theorem estimate (ht : T ≤ 4) : ‖u‖ ≤ 9 * ‖forcing u A‖ := by
  rw [show ‖u‖ = ‖u.val‖ from rfl,Energy.norm_eq]
  exact (add_le_add (M.path_bound u ht) (add_le_add (M.lift_bound u ht)
    (M.velocity_bound u))).trans_eq (by ring)

end Curvature.Parabolic.HeatInverse.Model
