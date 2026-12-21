import Curvature.Einstein.FluxEstimate.Slice

/-!
# Integrated flux estimate for a current

Lemma 27.59. Apply the compact identity to each cutoff current.
For a fixed smaller radius the left side is bounded by the right
side for arbitrarily large radii. After passing to the limit in
that bound, remove the square root cutoffs using the weight lemma.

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

namespace Estimate

variable (h : Estimate b O e p Z s Λ H J C) (hf : ContDiff ℝ 1 f)
    (ht : ∀ x, f x ∈ Icc (-b/2) (b/2))
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ d) (hdJ : d * J ≤ Λ/2)

include h ht

omit [NormedSpace ℝ E] in
theorem inside (x : Space) : f x ∈ Ioo (-b) b := by
  constructor <;> linarith [(ht x).1,(ht x).2,h.positive]

include hf

theorem mem_localized (hR : 1 ≤ R) : MemLp (localized R f Z) 2 volume := by
  have hc : Continuous (graph f Z) :=
    h.continuous.comp_continuous (hf.continuous.prodMk continuous_id)
      (fun x => h.mem (Ioo_subset_Icc_self (h.inside ht x)) x)
  apply (((kappa_smooth hR).continuous.sqrt).smul hc).memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) (2*R))
  intro x hx
  by_contra hn
  have he := image_eq_zero_of_notMem_tsupport (mt (@kappa_support R hR x) hn)
  apply hx
  change Real.sqrt (kappa R x) • graph f Z x = 0
  rw [he,Real.sqrt_zero,zero_smul]

omit hf [NormedSpace ℝ E] in
include hd hdJ in
theorem flux_coercive (x : Space) :
    Λ/2 * ‖Z (f x,x)‖^2 ≤ flux f e p x := by
  have hh := Ioo_subset_Icc_self (h.inside ht x)
  have he := h.coercive _ hh x
  have hp := h.speed _ hh x
  have hj := (le_abs_self _).trans (show |fderiv ℝ f x (p (f x,x))| ≤ d * (J * ‖Z (f x,x)‖^2) from
    ((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul (hd x) hp (norm_nonneg _)
      ((norm_nonneg _).trans (hd x))))
  unfold flux
  linarith [mul_le_mul_of_nonneg_right hdJ (sq_nonneg ‖Z (f x,x)‖)]

include hd hdJ

theorem finite_estimate (hR : 1 ≤ R) :
    Λ/2 * lpNorm (localized R f Z) 2 volume ^ 2 ≤
      H * s (-b)^2 + (C + 2/(R:ℝ) * J) * ∫ t in Icc (-b) b, s t ^ 2 := by
  let k := kappa R
  let M := C + 2/(R:ℝ)*J
  have hc := h.toCurrent.cutoff (kappa_smooth hR)
  have hK := isCompact_closedBall (0:Space) (2*R)
  have hs := cut_support hR e p b
  have hu := hc.upper hf (h.inside ht) hK hs (s := fun t => M * s t ^ 2)
    (continuousOn_const.mul (h.bound.pow 2)) (h.slice_source hR)
  rw [integral_const_mul] at hu
  rw [square_norm (h.mem_localized hf ht hR),← integral_const_mul]
  refine le_trans ?_ (hu.trans (add_le_add_left (h.initial hR) _))
  apply integral_mono ((square_integrable (h.mem_localized hf ht hR)).const_mul _)
    (hc.flux_integrable hf (h.inside ht) hK hs)
  intro x
  change Λ/2 * ‖localized R f Z x‖ ^ 2 ≤ flux f (cut k e) (cut k p) x
  rw [localized_sq hR,cut_flux,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.flux_coercive ht hd hdJ x) (kappa_bounds hR _).1

theorem uniform_estimate (hR : 1 ≤ R) :
    Λ/2 * lpNorm (localized R f Z) 2 volume ^ 2 ≤
      H * s (-b)^2 + C * ∫ t in Icc (-b) b, s t ^ 2 := by
  let B := ∫ t in Icc (-b) b, s t ^ 2
  have hl : Tendsto (fun n : ℕ => H * s (-b)^2 + (C + 2/(n:ℝ)*J)*B) atTop
      (𝓝 (H*s (-b)^2 + C*B)) := by
    have hz : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop _
    simpa using (((hz.mul_const J).const_add C).mul_const B).const_add (H*s (-b)^2)
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop R] with n hn
  have hn' := hR.trans hn
  apply le_trans _ (h.finite_estimate hf ht hd hdJ hn')
  apply mul_le_mul_of_nonneg_left _ (half_pos h.lower).le
  have hr := h.mem_localized hf ht hR
  have hu := h.mem_localized hf ht hn'
  rw [square_norm hr,square_norm hu]
  apply integral_mono (square_integrable hr) (square_integrable hu)
  intro x
  simp only [localized_sq hR,localized_sq hn']
  exact mul_le_mul_of_nonneg_right (kappa_mono hR hn x) (sq_nonneg _)

theorem flux_estimate :
    MemLp (graph f Z) 2 volume ∧ lpNorm (graph f Z) 2 volume ^ 2 ≤
      (2/Λ) * (H * s (-b)^2 + C * ∫ t in Icc (-b) b, s t ^ 2) := by
  let B := H * s (-b)^2 + C * ∫ t in Icc (-b) b, s t ^ 2
  have hn : 0 ≤ B := add_nonneg (mul_nonneg h.energy (sq_nonneg _))
    (mul_nonneg h.error (integral_nonneg fun _ => sq_nonneg _))
  have hl := h.lower
  have hB : 0 ≤ (2/Λ)*B := by positivity
  let m := fun (n : ℕ) x => Real.sqrt (kappa (n+1) x)
  have ht' (x : Space) : Tendsto (fun n => m n x) atTop (𝓝 1) := by
    simpa [m] using ((kappa_tendsto x).comp (tendsto_add_atTop_nat 1)).sqrt
  have hu (n : ℕ) : lpNorm (m n • graph f Z) 2 volume ≤ Real.sqrt ((2/Λ)*B) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [show Λ/2 * lpNorm (m n • graph f Z) 2 volume ^ 2 ≤ B from
      h.uniform_estimate hf ht hd hdJ (Nat.succ_pos n)]
  obtain ⟨hm,hk⟩ := weight_limit (Real.sqrt_nonneg _) ht'
    (fun n => h.mem_localized hf ht (Nat.succ_pos n)) hu
  change MemLp ((1 : Space → ℝ) • graph f Z) 2 volume at hm
  change lpNorm ((1 : Space → ℝ) • graph f Z) 2 volume ≤ _ at hk
  rw [one_smul] at hm hk
  exact ⟨hm,(pow_le_pow_left₀ lpNorm_nonneg hk 2).trans_eq (Real.sq_sqrt hB)⟩

end Estimate
end Curvature.Einstein.GraphFlux
