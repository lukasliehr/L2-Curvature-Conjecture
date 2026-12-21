import Curvature.Initial.Inversion.Annulus.Basic

/-!
# Invertibility of the radius on the annular subspace

Definition `st:initial-inversion:setting`. Each multiplier is
bounded on the chosen band. The two maps are constructed directly
on L² classes, with no global lower frequency cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.Inversion
open Angular (Space)
open Sobolev (L2Class)

private theorem mult_mem {m : Space → ℝ} (hm : Measurable m)
    (hb : ∀ B : Band, ∃ c : ℝ, ∀ ξ ∈ B.shell, ‖m ξ‖ ≤ c) (h : Dstar) :
    MemLp (fun ξ => m ξ • h.val ξ) 2 volume := by
  obtain ⟨c,hc⟩ := hb (band h)
  refine MemLp.of_le_mul (c := c) (Lp.memLp h.val)
    (hm.aestronglyMeasurable.smul (Lp.memLp h.val).1) ?_
  filter_upwards [supported h] with ξ he
  by_cases hx : ξ ∈ (band h).shell
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hc _ hx) (norm_nonneg _)
  · simp [he hx]

private def scale {m : Space → ℝ} (hm : Measurable m)
    (hb : ∀ B : Band, ∃ c : ℝ, ∀ ξ ∈ B.shell, ‖m ξ‖ ≤ c) (h : Dstar) : Dstar :=
  ⟨(mult_mem hm hb h).toLp _,band h,by
    filter_upwards [supported h,(mult_mem hm hb h).coeFn_toLp] with ξ he hv hx
    exact hv.trans (by rw [he hx,smul_zero])⟩

private theorem scale_ae {m : Space → ℝ} (hm : Measurable m)
    (hb : ∀ B : Band, ∃ c : ℝ, ∀ ξ ∈ B.shell, ‖m ξ‖ ≤ c) (h : Dstar) :
    ⇑(scale hm hb h).val =ᵐ[volume] fun ξ => m ξ • h.val ξ :=
  (mult_mem hm hb h).coeFn_toLp

private theorem upper (B : Band) : ∃ c : ℝ, ∀ ξ ∈ B.shell, ‖‖ξ‖‖ ≤ c :=
  ⟨B.hi,fun _ hx => (norm_norm _).trans_le hx.2⟩

private theorem lower (B : Band) : ∃ c : ℝ, ∀ ξ ∈ B.shell, ‖‖ξ‖⁻¹‖ ≤ c := by
  refine ⟨B.lo⁻¹,fun ξ hx => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le B.pos hx.1 |>.trans_eq (one_div _)
    |> fun h => by simpa only [one_div] using h

private theorem scale_add (h k : Dstar) :
    scale measurable_norm upper (h+k) =
      scale measurable_norm upper h + scale measurable_norm upper k := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [scale_ae measurable_norm upper (h+k),scale_ae measurable_norm upper h,
    scale_ae measurable_norm upper k,Lp.coeFn_add h.val k.val,
    Lp.coeFn_add (scale measurable_norm upper h).val (scale measurable_norm upper k).val]
    with ξ ha hb hc hd he
  change (scale measurable_norm upper (h+k)).val ξ =
    ((scale measurable_norm upper h).val + (scale measurable_norm upper k).val) ξ
  rw [ha,he,Pi.add_apply,hb,hc,← smul_add]
  exact congrArg (‖ξ‖ • ·) hd

private theorem scale_smul (c : ℂ) (h : Dstar) :
    scale measurable_norm upper (c • h) = c • scale measurable_norm upper h := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [scale_ae measurable_norm upper (c • h),scale_ae measurable_norm upper h,
    Lp.coeFn_smul c h.val,Lp.coeFn_smul c (scale measurable_norm upper h).val]
    with ξ ha hb hd he
  change (scale measurable_norm upper (c • h)).val ξ = (c • (scale measurable_norm upper h).val) ξ
  rw [ha,he,Pi.smul_apply,hb,smul_comm]
  exact congrArg (‖ξ‖ • ·) hd

def radius : Dstar ≃ₗ[ℂ] Dstar where
  toFun := scale measurable_norm upper
  invFun := scale measurable_norm.inv lower
  map_add' := scale_add
  map_smul' := scale_smul
  left_inv h := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [scale_ae measurable_norm.inv lower (scale measurable_norm upper h),
      scale_ae measurable_norm upper h,supported h] with ξ h₁ h₂ he
    rw [h₁,h₂]
    by_cases hξ : ξ = 0
    · subst ξ
      simp [he (band h).origin]
    exact inv_smul_smul₀ (norm_ne_zero_iff.mpr hξ) _
  right_inv h := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [scale_ae measurable_norm upper (scale measurable_norm.inv lower h),
      scale_ae measurable_norm.inv lower h,supported h] with ξ h₁ h₂ he
    rw [h₁,h₂]
    by_cases hξ : ξ = 0
    · subst ξ
      simp [he (band h).origin]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ) _

theorem radius_ae (h : Dstar) :
    ⇑(radius h).val =ᵐ[volume] fun ξ => ‖ξ‖ • h.val ξ :=
  scale_ae measurable_norm upper h

theorem inverse_ae (h : Dstar) :
    ⇑(radius.symm h).val =ᵐ[volume] fun ξ => ‖ξ‖⁻¹ • h.val ξ :=
  scale_ae measurable_norm.inv lower h

theorem radius_mem (h : Dstar) : MemLp (fun ξ => ‖ξ‖ • h.val ξ) 2 volume :=
  (Lp.memLp (radius h).val).ae_eq (radius_ae h)

end Curvature.Initial.Inversion
