import Curvature.Analysis.CalderonZygmund.Newton.Local

/-!
# The distributional first derivative of the Newton kernel

For `sc:cz:newton` (a), cut away the singularity. Both sequences
converge under each compact test by domination with locally integrable
kernels. The same proof handles complex and real tests.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

namespace Cut
open RadialCutoff (c₀)

def regular (R : ℝ) (x : X) := (1 - χ R x) * N x

variable {R : ℝ} (hR : 0 < R)
include hR

theorem regular_smooth : ContDiff ℝ ∞ (regular R) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0:ℝ)) ?_
    filter_upwards [inner hR (x := 0) (by simpa using hR.le)] with y hy
    rw [regular,hy,sub_self,zero_mul]
  · exact (contDiffAt_const.sub (smooth hR).contDiffAt).mul (N_smooth hx)

theorem one_sub (x : X) : ‖1 - χ R x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (bounds hR x).2)]
  exact sub_le_self _ (bounds hR x).1

theorem regular_le (x : X) : ‖regular R x‖ ≤ ‖N x‖ := by
  rw [regular,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (one_sub hR x)

theorem regular_deriv (i : Fin 3) {x : X} (hx : x ≠ 0) :
    D i (regular R) x = (1 - χ R x) * G i x + N x * (-D i (χ R) x) := by
  have hc := (smooth hR).differentiable (by simp) x
  have he : fderiv ℝ (fun y => 1 - χ R y) x = 0 - fderiv ℝ (χ R) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).sub hc.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fun y => 1 - χ R y) x := (differentiableAt_const (1:ℝ)).sub hc
  unfold regular D
  rw [fderiv_fun_mul hd
    ((N_smooth hx).differentiableAt (by simp)),he,zero_sub]
  simp only [add_apply,smul_apply,smul_eq_mul,neg_apply]
  rw [show fderiv ℝ N x (axis i) = G i x from D_N i hx]

def derivativeCost : ℝ := (4*π)⁻¹ + (4*π)⁻¹ * (2*c₀)

theorem regular_bound (i : Fin 3) {x : X} (hx : x ≠ 0) :
    ‖D i (regular R) x‖ ≤ derivativeCost * ‖invSquare x‖ := by
  rw [regular_deriv hR i hx,invSquare,Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖^2)⁻¹),derivativeCost,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs (G i x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (one_sub hR x)).trans (G_abs i x)
  · rw [norm_mul,norm_neg,Real.norm_eq_abs (N x),N_abs]
    refine (mul_le_mul_of_nonneg_left (first_radial hR i x) (by positivity)).trans_eq ?_
    rw [← inv_pow]
    ring

theorem regular_outer {x : X} (hx : 2*R ≤ ‖x‖) : regular R =ᶠ[𝓝 x] N := by
  filter_upwards [outer hR hx] with y hy
  rw [regular,hy,sub_zero,one_mul]

omit hR in
def scale (n : ℕ) := ((n:ℝ)+1)⁻¹
omit hR in
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

omit hR in
theorem eventually_regular {x : X} (hx : x ≠ 0) :
    ∀ᶠ n in atTop, regular (scale n) =ᶠ[𝓝 x] N := by
  have hs : Tendsto scale atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n => 2 * scale n) atTop (𝓝 0) := by
    simpa using hs.const_mul (2:ℝ)
  filter_upwards [he.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn
  exact regular_outer (scale_pos n) hn.le

end Cut

open Cut

theorem weak_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (i : Fin 3) {f : X → E} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (∫ x, N x • D i f x) = -∫ x, G i x • f x := by
  have hd := (D_smooth i hf).continuous
  have hc := D_support i hk
  let L (n : ℕ) (x : X) := regular (scale n) x • D i f x
  let R (n : ℕ) (x : X) := D i (regular (scale n)) x • f x
  have hL (n) : Integrable (L n) :=
    (regular_smooth (scale_pos n)).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hd hc
  have hR (n) : Integrable (R n) :=
    (D_smooth i (regular_smooth (scale_pos n))).continuous.locallyIntegrable
      |>.integrable_smul_right_of_hasCompactSupport hf.continuous hk
  have he (n) : (∫ x, L n x) = -∫ x, R n x := by
    have hh := regular_smooth (scale_pos n)
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := axis i)
      (hR n) (hL n) (hh.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        hf.continuous hk)
      (fun x _ => hh.differentiable (by simp) x)
      (fun x _ => hf.differentiable (by simp) x)
  have ht : Tendsto (fun n => ∫ x, L n x) atTop (𝓝 (∫ x, N x • D i f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖N x • D i f x‖)
      (fun n => (hL n).aestronglyMeasurable)
      (N_local.integrable_smul_right_of_hasCompactSupport hd hc).norm ?_ ?_
    · intro n
      filter_upwards with x
      simp only [L,norm_smul]
      exact mul_le_mul_of_nonneg_right (regular_le (scale_pos n) x) (norm_nonneg _)
    · filter_upwards [ae_ne_origin] with x hx
      exact tendsto_const_nhds.congr' ((eventually_regular hx).mono
        fun _ h => congrArg (· • D i f x) h.eq_of_nhds.symm)
  have hu : Tendsto (fun n => ∫ x, R n x) atTop (𝓝 (∫ x, G i x • f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => derivativeCost * ‖invSquare x • f x‖)
      (fun n => (hR n).aestronglyMeasurable)
      ((invSquare_local.integrable_smul_right_of_hasCompactSupport hf.continuous hk).norm.const_mul _)
      ?_ ?_
    · intro n
      filter_upwards [ae_ne_origin] with x hx
      simp only [R,norm_smul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (regular_bound (scale_pos n) i hx) (norm_nonneg _)
    · filter_upwards [ae_ne_origin] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_regular hx] with n h
      change G i x • f x = D i (regular (scale n)) x • f x
      rw [← D_N i hx,D,D,h.fderiv_eq]
  exact tendsto_nhds_unique ht (hu.neg.congr' (.of_forall fun n => (he n).symm))

theorem weak_N (i : Fin 3) : Sobolev.HasWeakDeriv volume ⊤ [axis i] N (G i) := by
  refine ⟨locallyIntegrableOn_univ.mpr N_local,locallyIntegrableOn_univ.mpr (G_local i),fun φ => ?_⟩
  have he := weak_equation i φ.contDiff φ.hasCompactSupport
  simp only [Sobolev.testD_cons,Sobolev.testD_nil,List.length_singleton,pow_one,smul_eq_mul,
    neg_one_mul]
  simpa only [smul_eq_mul,mul_comm,D] using (neg_eq_iff_eq_neg.mpr he).symm

end Curvature.Elliptic.CZ
