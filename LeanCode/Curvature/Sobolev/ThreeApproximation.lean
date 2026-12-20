import Curvature.Sobolev.ThreeCutoff
import Curvature.Measure.Mollifier.H1
import Curvature.Measure.Mollifier.Product
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Approximation of weak gradients

Cutting off at radii tending to infinity gives compactly supported H¹
fields under either size bound. The smoothing errors in the undifferentiated
functions tend to zero in L², even when the original field is outside L².
We extract an almost everywhere convergent subsequence of those errors.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain 3 → E} {G : Domain 3 → Gradient 3 E}

/-- Both hypotheses imply the L² assertion after multiplication by any
continuous, compactly supported scalar coefficient. -/
theorem memLp_compact_mul (hs : MemLp f 6 ∨ MemLp (radialQuotient f) 2)
    {a : Domain 3 → ℝ} (ha : Continuous a) (hk : HasCompactSupport a) :
    MemLp (a • f) 2 := by
  rcases hs with hf|hf
  · haveI : ENNReal.HolderTriple 3 6 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
    exact hf.smul (ha.memLp_of_hasCompactSupport (p := 3) hk)
  · let w := fun x : Domain 3 ↦ Real.sqrt (1 + ‖x‖ ^ 2)
    have hw : Continuous w := by unfold w; fun_prop
    have hc : MemLp (a * w) ∞ volume := (ha.mul hw).memLp_of_hasCompactSupport hk.mul_right
    have he : a • f = (a * w) • radialQuotient f := by
      funext x
      have hp : w x ≠ 0 := by unfold w; positivity
      change a x • f x = (a x * w x) • ((w x)⁻¹ • f x)
      rw [mul_smul, smul_inv_smul₀ hp]
    rw [he]
    exact hf.smul hc

def truncGradient (R : ℝ) (f : Domain 3 → E) (G : Domain 3 → Gradient 3 E) :=
  cutoffR R • G + cutoffError R f

theorem truncGradient_memLp {R : ℝ} (hR : 0 < R)
    (hs : MemLp f 6 ∨ MemLp (radialQuotient f) 2) (hg : MemLp G 2) :
    MemLp (truncGradient R f G) 2 := by
  have hc : MemLp (cutoffR R) ∞ :=
    (cutoffR_smooth R).continuous.memLp_of_hasCompactSupport (cutoffR_compact hR)
  refine (hg.smul hc).add (memLp_piLp_iff.mpr fun j ↦ ?_)
  exact memLp_compact_mul hs (((cutoffR_smooth R).continuous_fderiv (by simp)).clm_apply
    continuous_const) ((cutoffR_compact hR).fderiv_apply ℝ (axis j))

theorem hasWeakGradient_truncation (h : HasWeakGradient ⊤ f G) (R : ℝ) :
    HasWeakGradient ⊤ (cutoffR R • f) (truncGradient R f G) :=
  h.mul_cutoff (cutoffR_smooth R).contDiffOn

theorem cutoffR_smul_tendsto {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hf : MemLp f p) :
    Tendsto (fun R ↦ eLpNorm (cutoffR R • f - f) p volume) atTop (𝓝 0) := by
  let S := fun R ↦ (ball (0 : Domain 3) R)ᶜ
  have hm (R) : MeasurableSet (S R) := measurableSet_ball.compl
  have hs (R) (x) (hx : x ∈ S R) : R ≤ ‖x‖ := by simpa [S, mem_ball] using hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_tail hp₀ hp hf S hm hs)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hm R)]
  apply eLpNorm_mono
  intro x
  change ‖cutoffR R x • f x - f x‖ ≤ _
  by_cases hx : x ∈ S R
  · rw [indicator_of_mem hx, ← show (cutoffR R x - 1) • f x = cutoffR R x • f x - f x by rw [sub_smul, one_smul], norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [show 0 ≤ cutoffR R x from cutoff_nonneg _],
      by linarith [show cutoffR R x ≤ 1 from cutoff_le_one _]⟩
  · have hx' : ‖x‖ < R := by simpa [S, mem_ball] using hx
    rw [cutoffR, cutoff_scaled_one hR hx'.le, one_smul, sub_self, norm_zero]
    exact norm_nonneg _

theorem truncGradient_tendsto (hs : MemLp f 6 ∨ MemLp (radialQuotient f) 2) (hg : MemLp G 2) :
    Tendsto (fun R ↦ eLpNorm (truncGradient R f G - G) 2 volume) atTop (𝓝 0) := by
  have h₁ := cutoffR_smul_tendsto (by norm_num) (by finiteness) hg
  have h₂ : Tendsto (fun R ↦ eLpNorm (cutoffError R f) 2 volume) atTop (𝓝 0) :=
    hs.elim cutoffError_tendsto cutoffError_radial_tendsto
  have ht := h₁.add h₂
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hc := (cutoffR_smooth R).continuous.aestronglyMeasurable.smul hg.1
  have he : AEStronglyMeasurable (cutoffError R f) volume := by
    simpa only [truncGradient, add_sub_cancel_left] using
      (truncGradient_memLp hR hs hg).1.sub hc
  rw [truncGradient, add_sub_right_comm]
  exact eLpNorm_add_le (hc.sub hg.1) he (by norm_num)

variable [FiniteDimensional ℝ E]

/-- Joint almost everywhere convergence and L² convergence of the gradients.
The smoothing errors are estimated relative to the compact truncations. -/
theorem exists_three_approximation (h : HasWeakGradient ⊤ f G) (hg : MemLp G 2)
    (hs : MemLp f 6 ∨ MemLp (radialQuotient f) 2) :
    ∃ v : ℕ → Domain 3 → E, (∀ n, HasCompactSupport (v n)) ∧
      (∀ n, ContDiff ℝ ∞ (v n)) ∧ (∀ᵐ x ∂volume, Tendsto (fun n ↦ v n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n ↦ eLpNorm (classicalGradient (v n) - G) 2 volume) atTop (𝓝 0) := by
  let R := fun n : ℕ ↦ (n : ℝ) + 1
  let u := fun n ↦ cutoffR (R n) • f
  let D := fun n ↦ truncGradient (R n) f G
  let ε := fun n ↦ ENNReal.ofReal (1 / R n)
  have hR (n) : 0 < R n := by unfold R; positivity
  have htR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε (n) : 0 < ε n := ENNReal.ofReal_pos.mpr (one_div_pos.mpr (hR n))
  have htε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using!
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hu (n) : MemLp (u n) 2 :=
    memLp_compact_mul hs (cutoffR_smooth _).continuous (cutoffR_compact (hR n))
  have hD (n) : MemLp (D n) 2 := truncGradient_memLp (hR n) hs hg
  have hsmooth (n) := exists_compact_H1_approximation
    (hasWeakGradient_truncation h (R n)) (hu n) (hD n) (cutoffR_compact (hR n)).smul_right (hε n)
  choose v hvK hvc hv using hsmooth
  have ht : Tendsto (fun n ↦ eLpNorm (v n - u n) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htε
      (fun _ ↦ zero_le) fun n ↦ (hv n).1.le
  have htm : TendstoInMeasure volume (fun n ↦ v n - u n) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n ↦ (hvc n).continuous.aestronglyMeasurable.sub (hu n).1)
      aestronglyMeasurable_zero (by simpa only [sub_zero] using ht)
  obtain ⟨k,hk,hk'⟩ := htm.exists_seq_tendsto_ae
  refine ⟨v ∘ k, fun n ↦ hvK _, fun n ↦ hvc _, ?_, ?_⟩
  · filter_upwards [hk'] with x hx
    have hu' : Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
      refine EventuallyEq.tendsto ((htR.eventually (eventually_ge_atTop ‖x‖)).mono ?_)
      intro n hn
      change cutoff ((R n)⁻¹ • x) • f x = f x
      rw [cutoff_scaled_one (hR n) hn, one_smul]
    have hz := hx.add (hu'.comp hk.tendsto_atTop)
    simpa only [Pi.zero_apply, zero_add, Function.comp_apply, Pi.sub_apply, sub_add_cancel] using hz
  · have ht' := htε.add ((truncGradient_tendsto hs hg).comp htR)
    rw [zero_add] at ht'
    have hvg : Tendsto (fun n ↦ eLpNorm (classicalGradient (v n) - G) 2 volume)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ ↦ zero_le) ?_
      intro n
      have hm := classicalGradient_memLp ((hvc n).of_le (by simp)) (hvK n) 2
      have he := eLpNorm_add_le (hm.1.sub (hD n).1) ((hD n).1.sub hg.1) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      rw [sub_add_sub_cancel] at he
      exact he.trans (add_le_add_left (hv n).2.le _)
    exact hvg.comp hk.tendsto_atTop

end Curvature.Sobolev
