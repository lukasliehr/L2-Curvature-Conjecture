import Curvature.Calculus.OriginHardy.Smooth
import Curvature.Sobolev.Homogeneous

/-!
# Hardy inequality at the origin

Part 2, `st:x3-007:origin-hardy`. Send the regularization parameter
to zero along a sequence converging almost everywhere and strongly
in gradient norm. Fatou's inequality then suffices for both limits.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Domain 3 → E}
    {G : Domain 3 → Gradient 3 E}

/-- Real scalar multiplication also covers complex-valued fields.
The inverse of zero is zero. -/
def originQuotient (f : Domain 3 → E) (x : Domain 3) : E := ‖x‖⁻¹ • f x

@[simp] theorem originQuotient_zero (f : Domain 3 → E) : originQuotient f 0 = 0 := by
  simp [originQuotient]

theorem originQuotient_congr {f' : Domain 3 → E} (h : f =ᵐ[volume] f') :
    originQuotient f =ᵐ[volume] originQuotient f' :=
  h.mono fun x he => congrArg (‖x‖⁻¹ • ·) he

variable [FiniteDimensional ℝ E]

theorem origin_hardy (h : HasWeakGradient ⊤ f G) (hg : MemLp G 2) (hf : MemLp f 6) :
    MemLp (originQuotient f) 2 ∧
      eLpNorm (originQuotient f) 2 volume ≤ 2 * eLpNorm G 2 volume := by
  obtain ⟨v,hk,hc,ha,ht⟩ := exists_three_approximation h hg (Or.inl hf)
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have hd (n) : ContDiff ℝ 1 (v n) := (hc n).of_le (by simp)
  have hm (n) := (OriginHardy.mem (he n) (hd n) (hk n)).1
  have hn : ∀ᵐ x ∂volume,
      Tendsto (fun n => OriginHardy.regularized (ε n) (v n) x) atTop (𝓝 (originQuotient f x)) := by
    have hz : ∀ᵐ x : Domain 3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz,ha] with x hx hv
    have hh := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add
      (show Tendsto ε atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)).sqrt
    rw [add_zero,Real.sqrt_sq (norm_nonneg _)] at hh
    exact (hh.inv₀ (norm_ne_zero_iff.mpr hx)).smul hv
  have H : eLpNorm (originQuotient f) 2 volume ≤ 2 * eLpNorm G 2 volume := by
    have hu := ht.add (tendsto_const_nhds (x := eLpNorm G 2 volume))
    rw [zero_add] at hu
    have hb := ENNReal.Tendsto.const_mul (a := 2) hu (Or.inr (by finiteness))
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hn).trans
    apply le_trans _ hb.liminf_eq.le
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    have hD := classicalGradient_memLp (hd n) (hk n) 2
    have h₀ := eLpNorm_add_le (hD.1.sub hg.1) hg.1 (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    rw [sub_add_cancel] at h₀
    exact (OriginHardy.bound (he n) (hd n) (hk n)).trans (mul_le_mul_right h₀ _)
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hm hn,
    H.trans_lt (ENNReal.mul_lt_top (by finiteness) hg.2)⟩,H⟩

/-- The weaker denominator used for the central weight. -/
theorem radial_hardy (h : HasWeakGradient ⊤ f G) (hg : MemLp G 2) (hf : MemLp f 6) :
    MemLp (radialQuotient f) 2 ∧
      eLpNorm (radialQuotient f) 2 volume ≤ 2 * eLpNorm G 2 volume := by
  obtain ⟨h₁,h₂⟩ := origin_hardy h hg hf
  have hm : Continuous (fun x : Domain 3 => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) :=
    (continuous_const.add (continuous_id.norm.pow 2)).sqrt.inv₀
      (fun x => by change Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0; positivity)
  have he : ∀ᵐ x ∂volume, ‖radialQuotient f x‖ ≤ ‖originQuotient f x‖ := by
    have hz : ∀ᵐ x : Domain 3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with x hx
    rw [radialQuotient,originQuotient,norm_smul,norm_smul,
      Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (norm_pos_iff.mpr hx)
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
        |> (by simpa only [one_div] using ·)) (norm_nonneg _)
  exact ⟨h₁.of_le (hm.aestronglyMeasurable.smul hf.1) he,(eLpNorm_mono_ae he).trans h₂⟩

namespace Homogeneous.DotH1

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

theorem hardy (u : DotH1 𝕜 E) (he : f =ᵐ[volume] ⇑u.value) :
    MemLp (originQuotient f) 2 ∧
      eLpNorm (originQuotient f) 2 volume ≤ 2 * eLpNorm u.gradient 2 volume := by
  obtain ⟨hm,hb⟩ := origin_hardy u.weak (Lp.memLp _) (Lp.memLp _)
  exact ⟨hm.ae_eq (originQuotient_congr he.symm),by rw [eLpNorm_congr_ae (originQuotient_congr he)]; exact hb⟩

end Homogeneous.DotH1

end Curvature.Sobolev
