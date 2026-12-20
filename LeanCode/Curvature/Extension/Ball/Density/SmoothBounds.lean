import Curvature.Extension.Ball.Density.Shell
import Curvature.Extension.Ball.Density.Approximation.Norms
import Curvature.Extension.Ball.Density.Weak

/-!
# Sharp bookkeeping for the first two Sobolev orders

For smooth inputs we glue the three regions, ignoring just the null
sphere. The resulting norms are finite. The same constants control
differences of smooth inputs before taking limits.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f g : Domain d → E} {c x : Domain d} {R : ℝ} {p : ℝ≥0∞}

theorem memLp_ball_of_continuous (hf : Continuous f) (p : ℝ≥0∞) (c : Domain d) (R : ℝ) :
    MemLp f p (volume.restrict (ball c R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf.continuousOn
  haveI : IsFiniteMeasure (volume.restrict (ball c R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using
    hC x (ball_subset_closedBall hx)

section

variable [NormedSpace ℝ E]

theorem D₁_germ (h : f =ᶠ[𝓝 x] g) : D₁ f x = D₁ g x :=
  congrArg first h.fderiv_eq

theorem D₂_germ (h : f =ᶠ[𝓝 x] g) : D₂ f x = D₂ g x :=
  congrArg second (h.fderiv (𝕜 := ℝ)).fderiv_eq

theorem D₁_zero (h : f =ᶠ[𝓝 x] 0) : D₁ f x = 0 := by
  rw [D₁_germ h, D₁]
  simp only [fderiv_zero]
  rfl

theorem D₂_zero (h : f =ᶠ[𝓝 x] 0) : D₂ f x = 0 := by
  rw [D₂_germ h, D₂]
  simp only [fderiv_zero]
  rfl

end

theorem orderedSize_finite {μ : Set (Domain d)} {G : Domain d → Gradient d E}
    {T : Domain d → Hessian d E} {hμ : IsOpen μ}
    (hf : MemLp f p (volume.restrict μ)) (hg : MemLp G p (volume.restrict μ))
    (ht : MemLp T p (volume.restrict μ)) :
    orderedSize ⟨μ,hμ⟩ k p f G T < ⊤ := by
  unfold orderedSize
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hf.2, by split; exact hg.2; simp⟩,
    by split; exact ht.2; simp⟩

private theorem pack₁ (q a b c : ℝ≥0∞) :
    (1+q)*b + (c + q*(2*c+a*b)) ≤ (1+q*(3+a))*(b+c) := by
  have hb : b ≤ b+c := le_add_right le_rfl
  have hc : c ≤ b+c := le_add_left le_rfl
  calc
    _ = b+c + q*(b + 2*c+a*b) := by ring
    _ ≤ b+c + q*((b+c) + 2*(b+c)+a*(b+c)) := by gcongr
    _ = _ := by ring

private theorem pack₂ (q a b c f g t : ℝ≥0∞) :
    (1+q)*f + (g + q*(2*g+a*f)) + (t + q*(4*t+b*g+c*f)) ≤
      (1+q*(7+a+b+c))*(f+g+t) := by
  let L := f+g+t
  have hf : f ≤ L := le_add_right (le_add_right le_rfl)
  have hg : g ≤ L := le_add_right (le_add_left le_rfl)
  have ht : t ≤ L := le_add_left le_rfl
  calc
    _ = L + q*(f + 2*g + a*f + 4*t + b*g + c*f) := by unfold L; ring
    _ ≤ L + q*(L + 2*L + a*L + 4*L + b*L + c*L) := by gcongr
    _ = _ := by unfold L; ring

namespace Cutoff

variable (χ : Cutoff d)

/-- The three constants with their common dependence on the geometric choices. -/
def bound (k : ℕ) (R : ℝ) (p : ℝ≥0∞) :=
  if k = 0 then M₀ d p else if k = 1 then χ.M₁ R p else χ.M₂ R p

theorem bound_pos (hR : 0 < R) (k : ℕ) (p : ℝ≥0∞) : 0 < χ.bound k R p := by
  have := χ.A₁_nonneg
  have := χ.A₂_nonneg
  have := distortion_pos d p
  unfold bound M₀ M₁ M₂
  split_ifs <;> positivity

local notation "μB" => (volume.restrict (ball c R))
local notation "μS" => (volume.restrict (shell c R))
local notation "D" => ENNReal.ofReal (distortion d p)

variable [NeZero d] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤) (hf : ContDiff ℝ ∞ f)

include hR hp hpt hf in
theorem extend_D₁_bound :
    AEStronglyMeasurable (D₁ (χ.extend c R f)) volume ∧
    eLpNorm (D₁ (χ.extend c R f)) p volume ≤ eLpNorm (D₁ f) p μB +
      (5 * D) * (2 * eLpNorm (D₁ f) p μB + ENNReal.ofReal (χ.A₁/R) * eLpNorm f p μB) := by
  obtain ⟨hm, he⟩ := χ.outside_D₁_bound (c := c) hR hp hpt hf
  have h := glued_norm (u := D₁ (χ.extend c R f)) (f := D₁ f) (g := D₁ (χ.outside c R f))
    hR hp (fun _ hx ↦ D₁_germ (((χ.agrees c R f).mono ball_subset_closedBall).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hx))) (fun _ hx ↦ D₁_germ ((χ.extend_shell c R f).eventuallyEq_of_mem
      ((shell_open c R).mem_nhds hx))) (fun _ hx ↦ D₁_zero (χ.extend_zero hR f hx))
      (D₁_continuous hf).aestronglyMeasurable hm
  rw [← mul_assoc] at he
  exact ⟨h.1, h.2.trans (add_le_add le_rfl he)⟩

include hR hp hpt hf in
theorem extend_D₂_bound :
    AEStronglyMeasurable (D₂ (χ.extend c R f)) volume ∧
    eLpNorm (D₂ (χ.extend c R f)) p volume ≤ eLpNorm (D₂ f) p μB +
      (5 * D) * (4 * eLpNorm (D₂ f) p μB +
        ENNReal.ofReal ((4*χ.A₁+18*d)/R) * eLpNorm (D₁ f) p μB +
          ENNReal.ofReal (χ.A₂/R^2) * eLpNorm f p μB) := by
  obtain ⟨hm, he⟩ := χ.outside_D₂_bound (c := c) hR hp hpt hf
  have h := glued_norm (u := D₂ (χ.extend c R f)) (f := D₂ f) (g := D₂ (χ.outside c R f))
    hR hp (fun _ hx ↦ D₂_germ (((χ.agrees c R f).mono ball_subset_closedBall).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hx))) (fun _ hx ↦ D₂_germ ((χ.extend_shell c R f).eventuallyEq_of_mem
      ((shell_open c R).mem_nhds hx))) (fun _ hx ↦ D₂_zero (χ.extend_zero hR f hx))
      (D₂_continuous hf).aestronglyMeasurable hm
  rw [← mul_assoc] at he
  exact ⟨h.1, h.2.trans (add_le_add le_rfl he)⟩

include hR hp hpt hf in
theorem smooth_bound (hk : k ≤ 2) :
    orderedSize ⊤ k p (χ.extend c R f) (D₁ (χ.extend c R f)) (D₂ (χ.extend c R f)) ≤
      ENNReal.ofReal (χ.bound k R p) *
        orderedSize (BallApprox.domain c R) k p f (D₁ f) (D₂ f) := by
  have h₀ := (χ.extend_bound (c := c) hR hp hpt hf.continuous.aestronglyMeasurable).2
  have h₁ := (χ.extend_D₁_bound (c := c) hR hp hpt hf).2
  have h₂ := (χ.extend_D₂_bound (c := c) hR hp hpt hf).2
  have hD := distortion_pos d p
  have ha := χ.A₁_nonneg
  have hb := χ.A₂_nonneg
  have h₀' : ENNReal.ofReal (M₀ d p) = 1 + 5 * D := by
    rw [M₀, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_ofNat]
  have h₁' : ENNReal.ofReal (χ.M₁ R p) = 1 + (5 * D) * (3 + ENNReal.ofReal (χ.A₁/R)) := by
    rw [M₁, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),
      ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 3) (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  have h₂' : ENNReal.ofReal (χ.M₂ R p) =
      1 + (5 * D) * (7 + ENNReal.ofReal (χ.A₁/R) +
        ENNReal.ofReal ((4*χ.A₁+18*d)/R) + ENNReal.ofReal (χ.A₂/R^2)) := by
    rw [M₂, show (7 + (5*χ.A₁+18*d)/R + χ.A₂/R^2) =
      (7 + χ.A₁/R + (4*χ.A₁+18*d)/R + χ.A₂/R^2) by ring,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  have ht : (volume : Measure (Domain d)).restrict
      ((⊤ : TopologicalSpace.Opens (Domain d)) : Set (Domain d)) = volume := Measure.restrict_univ
  unfold orderedSize
  dsimp only
  rw [ht]
  interval_cases k
  · norm_num [bound, BallApprox.domain]
    exact h₀
  · rw [h₀'] at h₀
    norm_num [bound, h₁', BallApprox.domain]
    exact (add_le_add h₀ h₁).trans (pack₁ _ _ _ _)
  · rw [h₀'] at h₀
    norm_num [bound, h₂', BallApprox.domain]
    exact (add_le_add (add_le_add h₀ h₁) h₂).trans (pack₂ _ _ _ _ _ _ _)

end Cutoff
end Curvature.Extension.Ball.Density
