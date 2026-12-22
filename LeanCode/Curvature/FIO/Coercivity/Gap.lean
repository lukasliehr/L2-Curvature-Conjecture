import Curvature.FIO.Coercivity.Radial

/-!
# Removing one radius from the defect equation

Lemma 26.11 (`st:fd028-2:coercivity`). Compress the form to
arbitrary input and test bands. The output of Z need not have
bounded support. At second order the test carries the output
radius, so no second derivative of the error T is required.
Density of the annular tests removes the output cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false


variable (Z : Dstar →ₗ[ℂ] Scalar) (T T₁ : Dstar → Scalar)
    (hz : ∃ C : ℝ, ∀ f, ‖Z f‖ ≤ C * ‖f.val‖)
    (ht : ∀ f, Radial (T f) (T₁ f))
    (hr : ∀ f, Radial (Z f) (T₁ f - Z (r f)))

private theorem make_form (hz : ∃ C : ℝ, ∀ f, ‖Z f‖ ≤ C * ‖f.val‖) (A B : Band) :
    ∃ H : Gap.Form (Supported A) (Supported B), ∀ f g,
      H f g = ⟪g.val,Z (onBand A f)⟫_ℂ := by
  obtain ⟨C,hC⟩ := hz
  let R : Supported A →L[ℂ] Scalar :=
    (Z.comp (onBand A)).mkContinuous C fun f => hC (onBand A f)
  exact ⟨(((innerSL ℂ).comp (Supported B).subtypeL).flip.comp R),fun _ _ => rfl⟩

variable {τ : ℝ} (hτ : 0 ≤ τ)
    (hv : ∀ f : Dstar, ‖T f‖ ≤ 6 * τ * ‖f.val‖)
    (hd : ∀ f : Dstar, ‖T₁ f‖ ≤ 6 * τ * ‖(r f).val‖)

include hz ht hr hτ hv hd

theorem gap_band (A B : Band) (f : Supported A) (g : Supported B) :
    ‖⟪g.val,Z (onBand A f)⟫_ℂ‖ ≤ 3 * τ * ‖f‖ * ‖g‖ := by
  obtain ⟨H,hH⟩ := make_form Z hz A B
  let L := Gap.L (bandRadius A) (bandRadius B)
  have he (u : Supported A) (v : Supported B) :
      L H u v = ⟪v.val,T₁ (onBand A u)⟫_ℂ := by
    change H (bandRadius A u) v + H u (bandRadius B v) = _
    rw [hH,hH,onBand_radius,
      ← (band_radial B v).inner (hr (onBand A u)),← inner_add_right,add_sub_cancel]
  have h₂ (u : Supported A) (v : Supported B) :
      ‖L (L H) u v‖ ≤ 12 * τ * ‖bandRadius A u‖ * ‖bandRadius B v‖ := by
    change ‖L H (bandRadius A u) v + L H u (bandRadius B v)‖ ≤ _
    rw [he,he,onBand_radius,
      (band_radial B v).inner (ht (r (onBand A u))),← inner_add_right]
    refine (norm_inner_le_norm ..).trans ?_
    have hb := (norm_add_le ..).trans (add_le_add (hv (r (onBand A u))) (hd (onBand A u)))
    rw [← onBand_radius] at hb ⊢
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg (bandRadius B v).val)).trans_eq ?_
    change ‖bandRadius B v‖ * (6 * τ * ‖bandRadius A u‖ + 6 * τ * ‖bandRadius A u‖) = _
    ring
  have hh := Gap.second_supported (localRadius A) (localRadius B)
    (H := H) (by positivity : 0 ≤ 12 * τ) h₂ f g
  rw [← hH]
  exact hh.trans_eq (by ring)

theorem gap_bound (f : Dstar) : ‖Z f‖ ≤ 3 * τ * ‖f.val‖ := by
  have hh (g : Scalar) : ‖⟪g,Z f⟫_ℂ‖ ≤ 3 * τ * ‖f.val‖ * ‖g‖ := by
    refine annular_dense.induction_on g
      (isClosed_le (continuous_id.inner continuous_const).norm (continuous_const.mul continuous_norm)) ?_
    intro u
    exact gap_band Z T T₁ hz ht hr hτ hv hd _ _ (localize f) (localize u)
  have ha := hh (Z f)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at ha
  by_cases hn : Z f = 0
  · rw [hn,norm_zero]
    positivity
  exact le_of_mul_le_mul_right ha (norm_pos_iff.mpr hn)

end Curvature.FIO.Coercivity
