import Curvature.Extension.Ball.Density.Polar
import Curvature.Measure.BallsDensity
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The two-reflection extension on arbitrary balls

Lemma 4.31 (`st:fourier:ball-extension`, part01.tex lines 5793–5954).
A separate extension from the infinite moment construction is needed
for the prescribed constants. Both its formula and its boundary values
are independent of the order and exponent.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

abbrev Hessian (d : ℕ) (E : Type*) [NormedAddCommGroup E] := Gradient d (Gradient d E)

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain d → E} {c x : Domain d} {R : ℝ}

def first (A : Domain d →L[ℝ] E) : Gradient d E := WithLp.toLp 2 (fun i => A (axis i))

def second (T : Domain d →L[ℝ] Domain d →L[ℝ] E) : Hessian d E :=
  WithLp.toLp 2 fun i => first (T (axis i))

def D₁ (f : Domain d → E) (x : Domain d) : Gradient d E := first (fderiv ℝ f x)
def D₂ (f : Domain d → E) (x : Domain d) : Hessian d E := second (fderiv ℝ (fderiv ℝ f) x)

theorem D₁_continuous (hf : ContDiff ℝ (∞ : ℕ∞ω) f) : Continuous (D₁ f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem D₂_continuous (hf : ContDiff ℝ (∞ : ℕ∞ω) f) : Continuous (D₂ f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      (((hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuous_fderiv
        (by simp)).clm_apply continuous_const).clm_apply continuous_const))

theorem D₁_compact (hf : HasCompactSupport f) : HasCompactSupport (D₁ f) :=
  (hf.fderiv ℝ).comp_left (g := first) (by ext; rfl)

theorem D₂_compact (hf : HasCompactSupport f) : HasCompactSupport (D₂ f) :=
  ((hf.fderiv ℝ).fderiv ℝ).comp_left (g := second) (by ext; rfl)

/-- Cutoffs are fixed before the input function and exponent. -/
structure Cutoff (d : ℕ) where
  η : Domain d → ℝ
  smooth : ContDiff ℝ (∞ : ℕ∞ω) η
  radial : ∀ x y, ‖x‖ = ‖y‖ → η x = η y
  range : ∀ x, η x ∈ Icc (0:ℝ) 1
  plateau : ∀ᶠ x in 𝓝ˢ (closedBall (0 : Domain d) 1), η x = 1
  support : tsupport η ⊆ ball 0 (5/4)

namespace Cutoff

variable (χ : Cutoff d)

theorem compact : HasCompactSupport χ.η :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (χ.support.trans ball_subset_closedBall)

/-- The default radii are 9/8 and 19/16. -/
def standard (d : ℕ) : Cutoff d where
  η x := Real.smoothTransition (((19/16:ℝ)^2 - ‖x‖ ^ 2) / ((19/16:ℝ)^2 - (9/8:ℝ)^2))
  smooth := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)
  radial _ _ he := by simp only [he]
  range _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  plateau := by
    filter_upwards [isOpen_ball.mem_nhdsSet.mpr
      (closedBall_subset_ball (by norm_num : (1:ℝ) < 9/8))] with x hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (19/16:ℝ)^2 - (9/8:ℝ)^2), one_mul]
    exact sub_le_sub_left (sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr
      (by simpa [mem_ball] using (show dist x 0 ≤ (9/8:ℝ) from le_of_lt hx))) _
  support := by
    refine subset_trans ?_ (closedBall_subset_ball (by norm_num : (19/16:ℝ) < 5/4))
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hx.le)) (by norm_num))

def A₁ : ℝ := ⨆ x, ‖D₁ χ.η x‖
def A₂ : ℝ := ⨆ x, ‖D₂ χ.η x‖

theorem D₁_le (x : Domain d) : ‖D₁ χ.η x‖ ≤ χ.A₁ := by
  obtain ⟨C, hC⟩ := (D₁_compact χ.compact).exists_bound_of_continuous (D₁_continuous χ.smooth)
  exact le_ciSup (f := fun x => ‖D₁ χ.η x‖) ⟨C, forall_mem_range.mpr hC⟩ x

theorem D₂_le (x : Domain d) : ‖D₂ χ.η x‖ ≤ χ.A₂ := by
  obtain ⟨C, hC⟩ := (D₂_compact χ.compact).exists_bound_of_continuous (D₂_continuous χ.smooth)
  exact le_ciSup (f := fun x => ‖D₂ χ.η x‖) ⟨C, forall_mem_range.mpr hC⟩ x

theorem A₁_nonneg : 0 ≤ χ.A₁ := (norm_nonneg _).trans (χ.D₁_le 0)
theorem A₂_nonneg : 0 ≤ χ.A₂ := (norm_nonneg _).trans (χ.D₂_le 0)

def scaled (c : Domain d) (R : ℝ) (x : Domain d) : ℝ := χ.η (R⁻¹ • (x-c))

theorem scaled_smooth (c : Domain d) (R : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (χ.scaled c R) :=
  χ.smooth.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem scaled_range (c : Domain d) (R : ℝ) (x : Domain d) : χ.scaled c R x ∈ Icc (0:ℝ) 1 :=
  χ.range _

theorem scaled_one (hR : 0 < R) (hx : x ∈ closedBall c R) :
    χ.scaled c R =ᶠ[𝓝 x] fun _ => 1 := by
  have hm : R⁻¹ • (x-c) ∈ closedBall (0 : Domain d) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_le_iff₀ hR, mul_one]
    exact mem_closedBall_iff_norm.mp hx
  have hc : Continuous (fun x : Domain d => R⁻¹ • (x-c)) := by fun_prop
  exact hc.continuousAt.eventually (χ.plateau.filter_mono (nhds_le_nhdsSet hm))

theorem scaled_zero (hR : 0 < R) (hx : 5*R/4 ≤ ‖x-c‖) :
    χ.scaled c R =ᶠ[𝓝 x] fun _ => 0 := by
  have hm : R⁻¹ • (x-c) ∉ tsupport χ.η := by
    intro h
    have hh := χ.support h
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_lt_iff₀ hR] at hh
    linarith
  have hc : Continuous (fun x : Domain d => R⁻¹ • (x-c)) := by fun_prop
  filter_upwards [hc.continuousAt (isClosed_tsupport χ.η |>.isOpen_compl |>.mem_nhds hm)] with y hy
  exact image_eq_zero_of_notMem_tsupport (f := χ.η) (x := R⁻¹ • (y-c)) hy

def outside (c : Domain d) (R : ℝ) (f : Domain d → E) (x : Domain d) : E :=
  χ.scaled c R x • ((3:ℝ) • f (P 1 c R x) - (2:ℝ) • f (P 2 c R x))

/-- The representative uses the original value at the inner sphere. -/
def extend (c : Domain d) (R : ℝ) (f : Domain d → E) (x : Domain d) : E :=
  if ‖x-c‖ ≤ R then f x else χ.outside c R f x

theorem agrees (c : Domain d) (R : ℝ) (f : Domain d → E) :
    EqOn (χ.extend c R f) f (closedBall c R) :=
  fun _ hx => if_pos (mem_closedBall_iff_norm.mp hx)

theorem outside_zero (hR : 0 < R) (f : Domain d → E) (hx : 5*R/4 ≤ ‖x-c‖) :
    χ.outside c R f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [χ.scaled_zero hR hx] with y hy
  rw [outside, hy, zero_smul]

theorem extend_zero (hR : 0 < R) (f : Domain d → E) (hx : 5*R/4 ≤ ‖x-c‖) :
    χ.extend c R f =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous (fun x : Domain d => ‖x-c‖) := by fun_prop
  filter_upwards [χ.outside_zero hR f hx, hc.continuousAt.eventually
    (lt_mem_nhds (show R < ‖x-c‖ by linarith))] with y hy hy'
  exact (if_neg (not_le_of_gt hy')).trans hy

theorem extend_compact (hR : 0 < R) (f : Domain d → E) (c : Domain d) :
    HasCompactSupport (χ.extend c R f) :=
  HasCompactSupport.intro (isCompact_closedBall c (5*R/4)) fun _ hx =>
    (χ.extend_zero hR f (not_le.mp (mt mem_closedBall_iff_norm.mpr hx)).le).eq_of_nhds

def M₀ (d : ℕ) (p : ℝ≥0∞) := 1 + 5 * distortion d p

def M₁ (R : ℝ) (p : ℝ≥0∞) := 1 + 5 * distortion d p * (3 + χ.A₁ / R)

def M₂ (R : ℝ) (p : ℝ≥0∞) :=
  1 + 5 * distortion d p * (7 + (5*χ.A₁ + 18*d)/R + χ.A₂/R^2)

end Cutoff
end Curvature.Extension.Ball.Density
