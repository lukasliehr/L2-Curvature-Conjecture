import Curvature.Sobolev.Interpolation
import Curvature.Sobolev.RealSobolev

/-!
# Interpolation across three representatives of one physical field

Used for `st:fourier:ball-sobolev` and the translated compact seed
in `st:classical-extension:smooth`.
-/

open Filter MeasureTheory
noncomputable section

namespace Curvature.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Domain 3 → E} {r s : ℝ}

private theorem lower_norm_eq (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s)
    (u : Hs.realSpace s 3 E) (v : Hs.realSpace r 3 E)
    (hu : ⇑(Hs.realPhysical hs u) =ᵐ[volume] f)
    (hv : ⇑(Hs.realPhysical hr v) =ᵐ[volume] f) :
    ‖Hs.lower hrs u.val‖ = ‖v‖ := by
  have he : Hs.realPhysical hs u = Hs.realPhysical hr v := Lp.ext (hu.trans hv.symm)
  have he' : Hs.physical hs u.val = Hs.physical hr v.val := by
    rw [← Hs.embedL2_realPhysical, ← Hs.embedL2_realPhysical, he]
  have h : Hs.lower hrs u.val = v.val := by
    apply Hs.frequency_ext
    refine (Hs.frequency_lower hrs u.val).trans ?_
    have h₁ := Hs.fourier_physical hs u.val
    rw [he'] at h₁
    exact h₁.symm.trans (Hs.fourier_physical hr v.val)
  rw [h]
  rfl

theorem interpolation_base {s₀ s₁ t : ℝ} (h₀ : 0 ≤ s₀) (h₁ : 0 ≤ s₁) (hr : 0 ≤ r)
    (hle : s₀ ≤ s₁) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : blend s₀ s₁ t = r)
    (u : Hs.realSpace s₀ 3 E) (v : Hs.realSpace s₁ 3 E) (w : Hs.realSpace r 3 E)
    (hu : ⇑(Hs.realPhysical h₀ u) =ᵐ[volume] f)
    (hv : ⇑(Hs.realPhysical h₁ v) =ᵐ[volume] f)
    (hw : ⇑(Hs.realPhysical hr w) =ᵐ[volume] f) :
    ‖w‖ ≤ ‖u‖ ^ (1-t) * ‖v‖ ^ t := by
  subst r
  have hmax := h₁.trans (le_max_right s₀ s₁)
  obtain ⟨U, hU⟩ : ∃ U : Hs.realSpace (max s₀ s₁) 3 E,
      ⇑(Hs.realPhysical hmax U) =ᵐ[volume] f := by
    have H := max_eq_right hle
    revert hmax
    rw [H]
    exact fun _ => ⟨v, hv⟩
  have h := Hs.real_interpolation ht ht' U
  rw [lower_norm_eq hr hmax _ U w hU hw, lower_norm_eq h₀ hmax _ U u hU hu,
    lower_norm_eq h₁ hmax _ U v hU hv] at h
  exact h

end Curvature.Sobolev
