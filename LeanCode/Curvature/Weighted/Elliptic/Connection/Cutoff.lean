import Curvature.Weighted.Elliptic.Potential.Cutoff

/-!
# Scale-independent second-order exterior cutoffs

For Lemma 16.21 (`st:fe016-1:connection`) the cutoff is one
above radius b and zero below a, with 1 < a < b ≤ 2. The same
argument applies to the fixed and adjustable profiles. Only the
profile enters the constant, independently of the dilation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real

noncomputable section

namespace Curvature.Weighted.Elliptic.Far
open Sobolev (axis directional coordinateDirections)
open Mixed (derivs)
open Multiplier (coefficient size)

structure Profile (m : X → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  inner : 1 < a
  order : a < b
  outer : b ≤ 2
  zero : ∀ x, ‖x‖ ≤ a → m x = 0
  one : ∀ x, b ≤ ‖x‖ → m x = 1

def rescale (m : X → ℝ) (R : ℝ) (x : X) := m (R⁻¹ • x)

def bound (m : X → ℝ) :=
  1 + ⨆ α : JetIndex 2, ENNReal.ofReal (√5 ^ degree α.val) *
    ⨆ x ∈ Metric.closedBall (0:X) 2, ‖derivs axis α.val m x‖ₑ

def localization (m : X → ℝ) := ENNReal.ofReal (4*√10) * bound m

variable {m : X → ℝ} {a b R : ℝ}

theorem standard : Profile χ (5/4) 2 :=
  ⟨cutoff.1,by norm_num,by norm_num,le_rfl,cutoff.2.2.1,cutoff.2.2.2⟩

def narrow (R r : ℝ) (x : X) := 1 - LocalCutoffs.cutoff ((1+r/R)/2) (r/R) x

theorem adjustable {r : ℝ} (hR : 1 ≤ R) (hr : R < r) (ht : r < 2*R) :
    Profile (narrow R r) ((1+r/R)/2) (r/R) := by
  have hp := zero_lt_one.trans_le hR
  have h₁ := (one_lt_div hp).mpr hr
  have h₂ := (div_lt_iff₀ hp).mpr ht
  obtain ⟨hd,_,h₀,_⟩ := LocalCutoffs.radial (V := X) (a := (1+r/R)/2) (b := r/R)
    (by linarith) (by linarith)
  refine ⟨contDiff_const.sub hd,by linarith,by linarith,h₂.le,fun x hx => ?_,fun x hx => ?_⟩
  · have hh : x ∈ Metric.closedBall (0:X) ((1+r/R)/2) := by rwa [Metric.mem_closedBall,dist_zero_right]
    rw [narrow,h₀ hh,Pi.one_apply,sub_self]
  · rw [narrow,LocalCutoffs.vanish x (by linarith) (by linarith),sub_zero]

theorem directional_scaled (hm : ContDiff ℝ ∞ m) (R : ℝ) (α : Index) (x : X) :
    derivs axis α (rescale m R) x = R⁻¹ ^ degree α * derivs axis α m (R⁻¹ • x) := by
  simpa only [Mixed.derivs_axis,zero_add,Sobolev.coordinateDirections_length,
    degree] using! congrFun (Sobolev.directional_affine hm (coordinateDirections α) 0 R⁻¹) x

private theorem directional_one (l : List X) (h : l ≠ []) :
    directional l (fun _ => (1:ℝ)) = 0 := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => simp [directional,funext_iff]
    | cons j l => rw [directional,ih (by simp)]; simp [funext_iff]

namespace Profile

variable (h : Profile m a b)
include h

theorem localization_finite : localization m < ⊤ := by
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,finite_iSup fun α => ?_⟩)
  have hc : Continuous (derivs axis α.val m) :=
    (Sobolev.directional_contDiff h.smooth _).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C)))
  exact iSup₂_le fun x hx => (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hC x hx))

theorem vanish (hR : 1 ≤ R) {x : X} (hx : ‖x‖ ≤ R*a) : rescale m R x = 0 := by
  have hp := zero_lt_one.trans_le hR
  refine h.zero _ ?_
  rwa [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp]

theorem plateau (hR : 1 ≤ R) {x : X} (hx : R*b ≤ ‖x‖) : rescale m R x = 1 := by
  have hp := zero_lt_one.trans_le hR
  refine h.one _ ?_
  rwa [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp]

theorem scaled_cost (hR : 1 ≤ R) :
    Multiplier.size (exterior R) 2 (rescale m R) ≤ bound m := by
  have hp := zero_lt_one.trans_le hR
  refine iSup_le fun α => ?_
  rw [eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (.of_forall fun x => ?_)
  change ‖coefficient (rescale m R) α.val x‖ₑ ≤ bound m
  rcases le_or_gt ‖x‖ (2*R) with hx|hx
  · have hs : R⁻¹ • x ∈ Metric.closedBall (0:X) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hp,mul_comm]
      exact hx
    have hz : weight x * R⁻¹ ≤ √5 := by
      rw [← div_eq_mul_inv,div_le_iff₀ hp,weight,Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
      nlinarith [sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2*R) |>.mpr hx]
    have hn := mul_nonneg (weight_pos x).le (inv_nonneg.mpr hp.le)
    rw [coefficient,directional_scaled h.smooth,← mul_assoc,← mul_pow,enorm_mul,
      Real.enorm_of_nonneg (pow_nonneg hn _)]
    refine le_trans ?_ (show _ ≤ bound m from le_add_self)
    refine le_iSup_of_le α (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hn hz _)) ?_)
    exact le_iSup₂_of_le (R⁻¹ • x) hs le_rfl
  · have he : rescale m R =ᶠ[𝓝 x] fun _ => 1 := by
      have hh := (mul_le_mul_of_nonneg_left h.outer hp.le).trans_lt
        (show R*2 < ‖x‖ by linarith)
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hh)]
        with y hy using h.plateau hR hy.le
    refine le_trans ?_ (show 1 ≤ bound m from le_self_add)
    rw [coefficient,Mixed.derivs_axis,
      (Sobolev.directional_congr he (coordinateDirections α.val)).self_of_nhds]
    by_cases hz : α.val = 0
    · simp [hz,directional]
    · have hne : coordinateDirections α.val ≠ [] := by
        intro hnil
        exact hz (degree_eq_zero.mp (by simpa [degree] using congrArg List.length hnil))
      simp [directional_one _ hne]

end Profile
end Curvature.Weighted.Elliptic.Far
