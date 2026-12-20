import Curvature.Extension.Ball.Density.Pointwise

/-!
# Lᵖ estimates for the exterior derivatives

The two reflected terms have the same polar distortion bound. They are
estimated first without the weights and then combined with coefficients
3 and −2. The resulting bounds retain the separate constants for each
input derivative order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Domain d → E} {c x : Domain d} {R j : ℝ} {p : ℝ≥0∞}

theorem shell_open (c : Domain d) (R : ℝ) : IsOpen (shell c R) := by
  have hc : Continuous (fun x ↦ ‖x-c‖) := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

section
variable [NormedSpace ℝ E]

theorem continuousAt_D₁ (h : ContDiffAt ℝ ∞ f x) : ContinuousAt (D₁ f) x := by
  have he : ContinuousAt (fun y i ↦ fderiv ℝ f y (axis i)) x :=
    continuousAt_pi.mpr fun i ↦ (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp he

theorem continuousAt_D₂ (h : ContDiffAt ℝ ∞ f x) : ContinuousAt (D₂ f) x := by
  have hc : ContinuousAt (H f) x :=
    (h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousAt_fderiv (by simp)
  have he (i : Fin d) : ContinuousAt (fun y j ↦ H f y (axis i) (axis j)) x :=
    continuousAt_pi.mpr fun j ↦ (hc.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hh : ContinuousAt (fun y i ↦ first (H f y (axis i))) x :=
    continuousAt_pi.mpr fun i ↦ (PiLp.continuous_toLp 2 _).continuousAt.comp (he i)
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp hh

end

local notation "μB" => (volume.restrict (ball c R))
local notation "μS" => (volume.restrict (shell c R))
local notation "D" => ENNReal.ofReal (distortion d p)

variable [NeZero d]

private theorem pulled_length (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hp : 1 ≤ p) (hpt : p < ⊤) (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable (fun x ↦ a * ‖f (P j c R x)‖) μS ∧
    eLpNorm (fun x ↦ a * ‖f (P j c R x)‖) p μS ≤
      ENNReal.ofReal a * (D * eLpNorm f p μB) := by
  have h := P_pullback (c := c) hR hj hj' hp hpt hf.aestronglyMeasurable
  refine ⟨h.1.norm.const_smul a, ?_⟩
  change eLpNorm (a • (fun x ↦ ‖(f ∘ P j c R) x‖)) p μS ≤ _
  rw [eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg ha]
  exact mul_le_mul_right h.2 _

omit [NeZero d] in
private theorem combine {u v w : Domain d → E} [NormedSpace ℝ E]
    (hp : 1 ≤ p) {A : ℝ≥0∞}
    (hu : AEStronglyMeasurable u μS ∧ eLpNorm u p μS ≤ A)
    (hv : AEStronglyMeasurable v μS ∧ eLpNorm v p μS ≤ A)
    (he : EqOn w ((3:ℝ) • u - (2:ℝ) • v) (shell c R)) :
    AEStronglyMeasurable w μS ∧ eLpNorm w p μS ≤ 5 * A := by
  have he' : w =ᵐ[μS] (3:ℝ) • u - (2:ℝ) • v := by
    filter_upwards [ae_restrict_mem (shell_measurable c R)] with x hx using he hx
  have hu' := hu.1.const_smul (3:ℝ)
  have hv' := hv.1.const_smul (2:ℝ)
  refine ⟨(hu'.sub hv').congr he'.symm, ?_⟩
  rw [eLpNorm_congr_ae he']
  refine (eLpNorm_sub_le hu' hv' hp).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  exact (add_le_add (mul_le_mul_right hu.2 _) (mul_le_mul_right hv.2 _)).trans_eq (by ring)

namespace Cutoff

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (χ : Cutoff d)
    (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤) (hf : ContDiff ℝ ∞ f)

include hR hp hpt hf in
theorem piece_D₁_bound (hj : 1 ≤ j) (hj' : j ≤ 2) :
    AEStronglyMeasurable (D₁ (χ.piece j c R f)) μS ∧
    eLpNorm (D₁ (χ.piece j c R f)) p μS ≤
      D * (2 * eLpNorm (D₁ f) p μB + ENNReal.ofReal (χ.A₁/R) * eLpNorm f p μB) := by
  have h₁ := pulled_length (c := c) hR hj hj' hp hpt (D₁_continuous hf)
    (by norm_num : (0:ℝ) ≤ 2)
  have h₀ := pulled_length (c := c) hR hj hj' hp hpt hf.continuous
    (div_nonneg χ.A₁_nonneg hR.le)
  have hm : ContinuousOn (D₁ (χ.piece j c R f)) (shell c R) :=
    fun x hx ↦ (continuousAt_D₁ (χ.piece_smooth hR j hx hf)).continuousWithinAt
  refine ⟨hm.aestronglyMeasurable (shell_measurable _ _), ?_⟩
  refine (eLpNorm_mono_ae_real ?_).trans ((eLpNorm_add_le h₁.1 h₀.1 hp).trans
    ((add_le_add h₁.2 h₀.2).trans_eq ?_))
  · filter_upwards [ae_restrict_mem (shell_measurable c R)] with x hx using χ.piece_D₁ hR hj hj' hx hf
  · rw [ENNReal.ofReal_ofNat]
    ring

include hR hp hpt hf in
theorem piece_D₂_bound (hj : 1 ≤ j) (hj' : j ≤ 2) :
    AEStronglyMeasurable (D₂ (χ.piece j c R f)) μS ∧
    eLpNorm (D₂ (χ.piece j c R f)) p μS ≤
      D * (4 * eLpNorm (D₂ f) p μB +
        ENNReal.ofReal ((4*χ.A₁+18*d)/R) * eLpNorm (D₁ f) p μB +
          ENNReal.ofReal (χ.A₂/R^2) * eLpNorm f p μB) := by
  have hA := χ.A₁_nonneg
  have h₂ := pulled_length (c := c) hR hj hj' hp hpt (D₂_continuous hf)
    (by norm_num : (0:ℝ) ≤ 4)
  have h₁ := pulled_length (c := c) hR hj hj' hp hpt (D₁_continuous hf)
    (by positivity : 0 ≤ (4*χ.A₁+18*d)/R)
  have h₀ := pulled_length (c := c) hR hj hj' hp hpt hf.continuous
    (div_nonneg χ.A₂_nonneg (sq_nonneg R))
  have hm : ContinuousOn (D₂ (χ.piece j c R f)) (shell c R) :=
    fun x hx ↦ (continuousAt_D₂ (χ.piece_smooth hR j hx hf)).continuousWithinAt
  refine ⟨hm.aestronglyMeasurable (shell_measurable _ _), ?_⟩
  have hs := (eLpNorm_add_le h₂.1 h₁.1 hp).trans (add_le_add h₂.2 h₁.2)
  refine (eLpNorm_mono_ae_real ?_).trans ((eLpNorm_add_le (h₂.1.add h₁.1) h₀.1 hp).trans
    ((add_le_add hs h₀.2).trans_eq ?_))
  · filter_upwards [ae_restrict_mem (shell_measurable c R)] with x hx using χ.piece_D₂ hR hj hj' hx hf
  · rw [ENNReal.ofReal_ofNat]
    ring

include hR hp hpt hf in
theorem outside_D₁_bound :
    AEStronglyMeasurable (D₁ (χ.outside c R f)) μS ∧
    eLpNorm (D₁ (χ.outside c R f)) p μS ≤
      5 * (D * (2 * eLpNorm (D₁ f) p μB + ENNReal.ofReal (χ.A₁/R) * eLpNorm f p μB)) := by
  apply combine hp (χ.piece_D₁_bound hR hp hpt hf le_rfl (by norm_num : (1:ℝ) ≤ 2))
    (χ.piece_D₁_bound hR hp hpt hf (by norm_num : (1:ℝ) ≤ 2) le_rfl)
  intro x hx
  have hs (j a : ℝ) : ContDiffAt ℝ ∞ (a • χ.piece j c R f) x :=
    (χ.piece_smooth hR j hx hf).const_smul a
  rw [outside_eq, D₁_sub (hs _ _) (hs _ _), D₁_const_smul (χ.piece_smooth hR _ hx hf),
    D₁_const_smul (χ.piece_smooth hR _ hx hf)]
  rfl

include hR hp hpt hf in
theorem outside_D₂_bound :
    AEStronglyMeasurable (D₂ (χ.outside c R f)) μS ∧
    eLpNorm (D₂ (χ.outside c R f)) p μS ≤
      5 * (D * (4 * eLpNorm (D₂ f) p μB +
        ENNReal.ofReal ((4*χ.A₁+18*d)/R) * eLpNorm (D₁ f) p μB +
          ENNReal.ofReal (χ.A₂/R^2) * eLpNorm f p μB)) := by
  apply combine hp (χ.piece_D₂_bound hR hp hpt hf le_rfl (by norm_num : (1:ℝ) ≤ 2))
    (χ.piece_D₂_bound hR hp hpt hf (by norm_num : (1:ℝ) ≤ 2) le_rfl)
  intro x hx
  have hs (j a : ℝ) : ContDiffAt ℝ ∞ (a • χ.piece j c R f) x :=
    (χ.piece_smooth hR j hx hf).const_smul a
  rw [outside_eq, D₂_sub (hs _ _) (hs _ _), D₂_const_smul (χ.piece_smooth hR _ hx hf),
    D₂_const_smul (χ.piece_smooth hR _ hx hf)]
  rfl

end Cutoff
end Curvature.Extension.Ball.Density
