import Curvature.Sobolev.HomogeneousConvolution.LowerKernel
import Curvature.Sobolev.HomogeneousConvolution.Local
import Curvature.Sobolev.ThreeCutoff

/-!
# Local convergence of the differentiated kernels

For gain two, differentiating the inner and outer cutoffs produces terms
dominated by a constant times `‖K x‖ / ‖x‖`, which is locally integrable.
Both terms vanish eventually away from zero.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Radial.Dyadic

open Sobolev

variable {K : X → ℂ} {γ : MultiIndex 3}

theorem axis_of_length_one (h : (∑ j, γ j) = 1) :
    ∃ j : Fin 3, coordinateDirections γ = [Sobolev.axis j] := by
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((coordinateDirections_length _).trans h)
  have he : v ∈ coordinateDirections γ := by rw [hv]; simp
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp he
  rw [(List.mem_replicate.mp hj).2] at hv
  exact ⟨j,hv⟩

private def extraWeight (K : X → ℂ) (x : X) := ‖x‖⁻¹ • K x

private theorem extra_integrable (hK : Homogeneous ((2 : ℤ)-3) K)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (A : ℝ) :
    IntegrableOn (extraWeight K) (ball 0 A) := by
  apply homogeneous_integrableOn_ball (d := 1) (Or.inl rfl) _ _ _ A
  · intro t ht x hx
    rw [extraWeight, extraWeight, hK t ht x hx, norm_smul, Real.norm_of_nonneg ht.le,
      smul_smul, smul_smul]
    congr 1
    norm_num [zpow_neg, mul_inv]
    field_simp
  · simp [extraWeight]
  · intro x hx
    exact ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul (hc _ hx)

private theorem partial_cutoff_bound {R : ℝ} (hR : 0 < R) (x : X) (j : Fin 3) :
    ‖fderiv ℝ (cutoffR R) x (Sobolev.axis j)‖ ≤ 2 * ‖x‖⁻¹ * cutoffGradientBound := by
  have hb := cutoffGradientBound_nonneg
  apply (PiLp.norm_apply_le (classicalGradient (cutoffR R) x) j).trans
  by_cases hx : x ∈ annulus R
  · obtain ⟨h₁,h₂⟩ := mem_annulus.mp hx
    apply (cutoffR_gradient_bound hR x).trans
    apply mul_le_mul_of_nonneg_right _ hb
    have hp : 0 < ‖x‖ := hR.trans_le h₁
    rw [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ hR, mul_comm]
    exact h₂
  · rw [cutoffR_gradient_off hR hx, norm_zero]
    positivity

private theorem partial_cutoff_off {R : ℝ} (hR : 0 < R) (x : X) (j : Fin 3)
    (hx : x ∉ annulus R) :
    fderiv ℝ (cutoffR R) x (Sobolev.axis j) = 0 := by
  change classicalGradient (cutoffR R) x j = 0
  rw [cutoffR_gradient_off hR hx]
  rfl

private def bump (N : ℕ) := cutoffR (scale N) - cutoffR (scale (-(N : ℤ)-1))

private theorem bump_bound (N : ℕ) (x : X) (j : Fin 3) :
    ‖fderiv ℝ (bump N) x (Sobolev.axis j)‖ ≤ 4 * cutoffGradientBound * ‖x‖⁻¹ := by
  rw [bump, fderiv_sub ((cutoffR_smooth _).differentiable (by simp) _)
    ((cutoffR_smooth _).differentiable (by simp) _), sub_apply]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (partial_cutoff_bound (scale_pos _) x j)
    (partial_cutoff_bound (scale_pos _) x j)).trans_eq (by ring)

private theorem bump_eventually {x : X} (hx : x ≠ 0) (j : Fin 3) :
    ∀ᶠ N in atTop, fderiv ℝ (bump N) x (Sobolev.axis j) = 0 := by
  have hp := norm_pos_iff.mpr hx
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop ‖x‖),
    ht.eventually (eventually_gt_atTop ‖x‖⁻¹)] with n hn hn'
  have h₁ : x ∉ annulus (scale n) := by
    exact fun h ↦ hn.not_ge (by simpa [scale] using (mem_annulus.mp h).1)
  have h₂ : x ∉ annulus (scale (-(n : ℤ) - 1)) := by
    have he : 2 * scale (-(n : ℤ) - 1) = ((2 : ℝ)^n)⁻¹ := by
      rw [scale, zpow_sub₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast]
      ring
    intro h
    have hh := (mem_annulus.mp h).2
    rw [he] at hh
    exact hn'.not_ge ((le_inv_comm₀ hp (by positivity)).mp hh)
  rw [bump, fderiv_sub ((cutoffR_smooth _).differentiable (by simp) _)
    ((cutoffR_smooth _).differentiable (by simp) _), sub_apply,
    partial_cutoff_off (scale_pos _) _ _ h₁, partial_cutoff_off (scale_pos _) _ _ h₂, sub_zero]

def truncPartial (K : X → ℂ) (j : Fin 3) (N : ℕ) (x : X) := fderiv ℝ (trunc K N) x (Sobolev.axis j)

theorem truncPartial_integrable (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (j : Fin 3) (N : ℕ) : Integrable (truncPartial K j N) := by
  have h : ContDiff ℝ ∞ (trunc K N) := packet_smooth hc (scale_pos _) (scale_pos _)
  have hk : HasCompactSupport (trunc K N) := packet_compact K (scale_pos _) (scale_pos _)
  exact ((h.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hk.fderiv_apply ℝ (Sobolev.axis j))

private theorem truncPartial_eq (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    {j : Fin 3} (hj : coordinateDirections γ = [Sobolev.axis j]) (N : ℕ) {x : X} (hx : x ≠ 0) :
    truncPartial K j N x = trunc (lowerKernel γ K) N x + fderiv ℝ (bump N) x (Sobolev.axis j) • K x := by
  have hd : Differentiable ℝ (bump N) :=
    ((cutoffR_smooth _).differentiable (by simp)).sub
      ((cutoffR_smooth _).differentiable (by simp))
  change fderiv ℝ (bump N • K) x (Sobolev.axis j) = bump N x • lowerKernel γ K x + _
  rw [fderiv_smul (hd x) ((hc _ hx).differentiableAt (by simp)), lowerKernel_off _ _ hx,
    hj, directional, directional]
  rfl

/-- Differentiated truncations converge to the lower kernel in L¹ on every ball.
Since the derivative is nontrivial and below the top, the gain is two. -/
theorem truncPartial_local_L1 (hK : Homogeneous ((2 : ℤ)-3) K)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    {j : Fin 3} (hj : coordinateDirections γ = [Sobolev.axis j]) (A : ℝ) :
    Tendsto (fun n ↦ eLpNorm ((ball 0 A).indicator (truncPartial K j n) -
      (ball 0 A).indicator (lowerKernel γ K)) 1 volume) atTop (𝓝 0) := by
  let μ := (volume : Measure X).restrict (ball 0 A)
  let J := lowerKernel γ K
  let c := 4 * cutoffGradientBound
  let D := fun x ↦ ‖J x‖ + c * ‖extraWeight K x‖ + ‖J x‖
  have ha : (∑ i, γ i) < 2 := by rw [← coordinateDirections_length, hj]; simp
  have hi : Integrable J μ :=
    lowerKernel_integrableOn_ball (d := 2) (Or.inr rfl) hK hc γ ha A
  have hi' : Integrable (extraWeight K) μ := extra_integrable hK hc A
  have hd : Integrable D μ := (hi.norm.add (hi'.norm.const_mul c)).add hi.norm
  have hm (n) : Integrable (truncPartial K j n - J) μ :=
    (truncPartial_integrable hc j n).integrableOn.sub hi
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (by rw [ae_iff]; simp)
  have he (n : ℕ) : ∀ᵐ x ∂μ, ‖(truncPartial K j n - J) x‖ₑ ≤ ‖D x‖ₑ := by
    filter_upwards [hne] with x hx
    apply enorm_le_iff_norm_le.mpr
    rw [Pi.sub_apply, truncPartial_eq hc hj n hx]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    apply le_trans _ (le_abs_self (D x))
    refine add_le_add_left (add_le_add (packet_bound J _ _ x) ?_) _
    rw [norm_smul]
    apply (mul_le_mul_of_nonneg_right (bump_bound n x j) (norm_nonneg _)).trans_eq
    rw [extraWeight, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  have hz : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ‖(truncPartial K j n - J) x‖ₑ) atTop (𝓝 0) := by
    filter_upwards [hne] with x hx
    apply EventuallyEq.tendsto
    filter_upwards [bump_eventually hx j, trunc_eventually (lowerKernel_zero γ K) x] with n hn hn'
    rw [Pi.sub_apply, truncPartial_eq hc hj n hx, hn, zero_smul, add_zero, hn']
    simp [J]
  have hh := tendsto_lintegral_of_dominated_convergence' (μ := μ)
    (F := fun n x ↦ ‖(truncPartial K j n - J) x‖ₑ) (f := fun _ ↦ 0)
    (fun x ↦ ‖D x‖ₑ) (fun n ↦ (hm n).aestronglyMeasurable.enorm) he hd.hasFiniteIntegral.ne hz
  rw [lintegral_zero] at hh
  simp_rw [← indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball,
    eLpNorm_one_eq_lintegral_enorm]
  exact hh

end Curvature.Extension.Radial.Dyadic
