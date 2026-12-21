import Curvature.Einstein.FluxEstimate.Compact

/-!
# Cutoff current estimates on each spatial slice

Lemma 27.59. Keep the error from differentiating the compact cutoff
separate. The hypotheses on slice integrals are used only at times
in the closed interval. No uniform bound on the state is required.

See `st:fd029-6:flux-estimate`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.GraphFlux
open Sobolev (axis)

variable {ℓ b : ℝ} {f : Space → ℝ} {O : Set Domain} {e : Domain → ℝ} {p : Domain → Space}

open Weights Current

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Domain → E} {s : ℝ → ℝ} {Λ H J C d : ℝ} {R : ℕ}

structure Estimate (b : ℝ) (O : Set Domain) (e : Domain → ℝ) (p : Domain → Space)
    (Z : Domain → E) (s : ℝ → ℝ) (Λ H J C : ℝ) : Prop
    extends Current (-b) b O e p where
  lower : 0 < Λ
  energy : 0 ≤ H
  momentum : 0 ≤ J
  error : 0 ≤ C
  continuous : ContinuousOn Z O
  bound : ContinuousOn s (Icc (-b) b)
  nonneg : ∀ t ∈ Icc (-b) b, 0 ≤ s t
  coercive : ∀ t ∈ Icc (-b) b, ∀ x, Λ * ‖Z (t,x)‖^2 ≤ e (t,x)
  upper : ∀ t ∈ Icc (-b) b, ∀ x, e (t,x) ≤ H * ‖Z (t,x)‖^2
  speed : ∀ t ∈ Icc (-b) b, ∀ x, ‖p (t,x)‖ ≤ J * ‖Z (t,x)‖^2
  state : ∀ t ∈ Icc (-b) b, MemLp (fun x => Z (t,x)) 2 volume
  state_bound : ∀ t ∈ Icc (-b) b, lpNorm (fun x => Z (t,x)) 2 volume ≤ s t
  source : ∀ t ∈ Icc (-b) b, Integrable (fun x => divergence e p (t,x))
  source_bound : ∀ t ∈ Icc (-b) b, lpNorm (fun x => divergence e p (t,x)) 1 volume ≤ C * s t ^ 2

def graph (f : Space → ℝ) (Z : Domain → E) (x : Space) := Z (f x,x)

def localized (R : ℕ) (f : Space → ℝ) (Z : Domain → E) :=
  (fun x => Real.sqrt (kappa R x)) • graph f Z

theorem localized_sq (hR : 1 ≤ R) (x : Space) :
    ‖localized R f Z x‖ ^ 2 = kappa R x * ‖Z (f x,x)‖^2 := by
  change ‖Real.sqrt (kappa R x) • Z (f x,x)‖ ^ 2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (kappa_bounds hR x).1]

omit [NormedSpace ℝ E] in
theorem square_integrable {U : Space → E} (hu : MemLp U 2 volume) :
    Integrable (fun x => ‖U x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    hu.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

omit [NormedSpace ℝ E] in
theorem square_norm {U : Space → E} (hu : MemLp U 2 volume) :
    lpNorm U 2 volume ^ 2 = ∫ x, ‖U x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem cut_support (hR : 1 ≤ R) (e : Domain → ℝ) (p : Domain → Space) (b : ℝ) :
    ∀ t ∈ Icc (-b) b, ∀ x ∉ Metric.closedBall (0:Space) (2*R),
      cut (kappa R) e (t,x) = 0 ∧ cut (kappa R) p (t,x) = 0 := by
  intro t _ x hx
  have he := image_eq_zero_of_notMem_tsupport (mt (@kappa_support R hR x) hx)
  simp [cut,he]

namespace Estimate

variable (h : Estimate b O e p Z s Λ H J C) (hR : 1 ≤ R)
include h

omit [NormedSpace ℝ E] in
theorem positive : 0 < b := by linarith [h.lt]

omit [NormedSpace ℝ E] in
theorem slice_square {t : ℝ} (ht : t ∈ Icc (-b) b) :
    (∫ x, ‖Z (t,x)‖ ^ 2) ≤ s t ^ 2 := by
  rw [← square_norm (h.state _ ht)]
  exact pow_le_pow_left₀ lpNorm_nonneg (h.state_bound _ ht) 2

include hR

omit [NormedSpace ℝ E] in
theorem initial : (∫ x, cut (kappa R) e (-b,x)) ≤ H * s (-b)^2 := by
  have ht := left_mem_Icc.mpr h.lt.le
  have hi := (h.toCurrent.cutoff (kappa_smooth hR)).initial_integrable
    (isCompact_closedBall _ _) (cut_support hR _ _ _)
  have he := (square_integrable (h.state _ ht)).const_mul H
  refine (integral_mono hi he ?_).trans ?_
  · intro x
    have h₀ := h.coercive _ ht x
    have h₁ := h.lower
    exact (mul_le_of_le_one_left ((mul_nonneg h₁.le (sq_nonneg _)).trans h₀)
      (kappa_bounds hR x).2).trans (h.upper _ ht x)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.slice_square ht) h.energy

omit [NormedSpace ℝ E] in
theorem slice_source (t : ℝ) (ht : t ∈ Icc (-b) b) :
    (∫ x, ‖divergence (cut (kappa R) e) (cut (kappa R) p) (t,x)‖) ≤
      (C + (2/(R:ℝ))*J) * s t ^ 2 := by
  have hK := h.toCurrent.cutoff (kappa_smooth hR)
  have hc := (hK.divergence_continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => hK.mem ht x)).norm
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) (2*R))
      (fun x hx => by
        by_contra hn
        exact hx (norm_eq_zero.mpr (hK.divergence_zero (isCompact_closedBall _ _)
          (cut_support hR _ _ _) ht hn))))
  let d := 2/(R:ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have he := (square_integrable (h.state t ht)).const_mul (d*J)
  refine (integral_mono hi ((h.source t ht).norm.add he) ?_).trans ?_
  · intro x
    simp only [Function.comp_apply,id_eq,Pi.add_apply]
    rw [h.toCurrent.cut_divergence (kappa_smooth hR) (h.mem ht x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_of_nonneg (kappa_bounds hR x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (kappa_bounds hR x).2
    · refine ((fderiv ℝ (kappa R) x).le_opNorm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (kappa_deriv hR x) (h.speed t ht x) (norm_nonneg _) hd
  · simp only [Pi.add_apply]
    rw [integral_add (h.source t ht).norm he,← lpNorm_one_eq_integral_norm (h.source t ht).1,
      integral_const_mul,add_mul]
    exact add_le_add (h.source_bound t ht)
      (mul_le_mul_of_nonneg_left (h.slice_square ht) (mul_nonneg hd h.momentum))

end Estimate
end Curvature.Einstein.GraphFlux
