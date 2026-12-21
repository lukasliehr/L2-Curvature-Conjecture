import Curvature.Parabolic.HeatInverse.Model
import Curvature.Parabolic.HeatInverse.Quadratic
import Curvature.Analysis.CurveIntegral

/-!
# Projecting a zero-trace energy solution

In `sc:parabolic:heat-inverse`, strong convergence in the time space follows by integrating the
squared differences. The projected path has derivative the
projected velocity and its bounded generator agrees almost
everywhere with the projection of the original lift term.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Parabolic.HeatInverse.Model
open Energy (μ Times Square primitive path velocity)
open CurveIntegral (extend)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X} (M : Model i j A)

def projection (n : ℕ) (u : Square T X) := (M.P n).compLpL 2 _ u

theorem projection_ae (n : ℕ) (u : Square T X) :
    ⇑(M.projection n u) =ᵐ[μ T] fun r => M.P n (u r) := (M.P n).coeFn_compLpL _

theorem projection_le (n : ℕ) (u : Square T X) : ‖M.projection n u‖ ≤ ‖u‖ :=
  Lp.norm_le_norm_of_ae_le ((M.projection_ae n u).mono fun _ he =>
    (congrArg norm he).trans_le (M.contract _ _))

theorem projection_tendsto (hT : 0 < T) (u : Square T X) :
    Tendsto (fun n => M.projection n u) atTop (𝓝 u) := by
  let f (n : ℕ) (r : ℝ) := ‖M.P n (u r) - u r‖ ^ 2
  have he (n) : ‖M.projection n u - u‖ ^ 2 = ∫ r, f n r ∂μ T := by
    rw [← prefix_end _ hT,prefix_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (M.projection n u) u,M.projection_ae n u] with r hr hp
    rw [hr,Pi.sub_apply,hp]
  have hm := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  have hc : Tendsto (fun n => ∫ r, f n r ∂μ T) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ T)) := by
    refine tendsto_integral_of_dominated_convergence (fun r => 4 * ‖u r‖^2)
      (fun n => ?_) (hm.const_mul 4) (fun n => .of_forall fun r => ?_) (.of_forall fun r => ?_)
    · exact (((M.P n).continuous.comp_aestronglyMeasurable (Lp.memLp u).1).sub
        (Lp.memLp u).1).norm.pow _
    · have h := (norm_sub_le (M.P n (u r)) (u r)).trans
        ((add_le_add (M.contract _ _) le_rfl).trans_eq (two_mul _).symm)
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
      ring
    · simpa only [f,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (((M.strong (u r)).sub_const (u r)).norm.pow 2)
  rw [integral_zero] at hc
  simp_rw [← he] at hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hc.sqrt

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {hT : 0 < T} (u : Energy.zero hT i j)

def trace (n : ℕ) (r : ℝ) := M.P n (i (extend hT.le (path u.val) r))

omit [CompleteSpace X] in
theorem trace_apply (n : ℕ) (r : Times T) :
    M.trace u n r.val = M.P n (i (path u.val r)) := by
  rw [trace,CurveIntegral.extend_coe]

omit [CompleteSpace X] in
theorem trace_continuous (n : ℕ) : Continuous (M.trace u n) :=
  (M.P n).continuous.comp (i.continuous.comp (CurveIntegral.continuous_extend _ _))

omit [CompleteSpace X] in
theorem trace_zero (n : ℕ) : M.trace u n 0 = 0 := by
  rw [show (0:ℝ) = (Energy.start hT).val from rfl,M.trace_apply,
    show path u.val (Energy.start hT) = 0 from u.property,map_zero,map_zero]

theorem trace_primitive (n : ℕ) (t : Times T) :
    M.trace u n t.val = primitive (M.projection n (velocity u.val)) t := by
  rw [M.trace_apply,zero_value,primitive,primitive,
    ← (M.P n).integral_comp_comm ((Energy.integrable (velocity u.val)).mono_measure
      (Energy.measure_le t))]
  exact integral_congr_ae (((M.projection_ae n _).filter_mono (ae_mono (Energy.measure_le t))).symm)

def applied (u : Energy.zero hT i j) (A : Z →L[𝕜] X) : Square T X :=
  A.compLpL 2 _ (Energy.lift u.val)

def forcing (u : Energy.zero hT i j) (A : Z →L[𝕜] X) : Square T X :=
  velocity u.val + applied u A

omit [CompleteSpace X] in
theorem trace_applied (n : ℕ) :
    ∀ᵐ r ∂μ T, M.projection n (applied u A) r = M.B n (M.trace u n r) := by
  filter_upwards [M.projection_ae n (applied u A),A.coeFn_compLpL (Energy.lift u.val),
    Energy.compatibility u.val,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
    with r h₁ h₂ h₃ hr
  let t : Times T := ⟨r,Ioo_subset_Icc_self hr⟩
  have hh := M.trace_apply u n t
  change M.trace u n r = _ at hh
  rw [h₁,applied,h₂,hh,M.B_project,← h₃ t.property,M.B_apply,M.commute]

theorem projected_bounds (n : ℕ) :
    ‖M.projection n (velocity u.val)‖ ≤ ‖forcing u A‖ ∧
    ‖M.projection n (applied u A)‖ ≤ ‖forcing u A‖ ∧
    ∀ t : Times T, RCLike.re ⟪M.trace u n t.val,M.B n (M.trace u n t.val)⟫_𝕜 ≤
      ‖forcing u A‖ ^ 2 := by
  have hf : M.projection n (velocity u.val) + M.projection n (applied u A) =
      M.projection n (forcing u A) := (map_add ((M.P n).compLpL 2 _) _ _).symm
  have he := energy_formula (M.B n) (M.symmetric n) (M.trace_continuous u n).continuousOn
    (M.trace_zero u n) (M.trace_primitive u n) (M.trace_applied u n) hf
  obtain ⟨hv,hw,hh⟩ := energy_bounds hT (M.B n) (M.nonnegative n) he
  have h := M.projection_le n (forcing u A)
  exact ⟨hv.trans h,hw.trans h,fun t => (hh t).trans (pow_le_pow_left₀ (norm_nonneg _) h _)⟩

end Curvature.Parabolic.HeatInverse.Model
