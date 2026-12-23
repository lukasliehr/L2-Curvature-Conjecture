import Curvature.ProductSlab.Completed.Restricted
import Curvature.ProductSlab.ShortWave.Slices

/-!
# Real functions on the product as complex functions on the strip

For Theorem `st:a25-short-atoms:wave`. A smooth real function on `W.J × ℝ³` extends to a complex
function on `ℝ × ℝ³` which is smooth on the closed strip. The coordinate operators of the completed
waves applied to the extension are the frame derivatives, the normal derivative and the wave
operator of the product. The Hermitian lengths of the extension are the real lengths, also after
restriction to a shorter window.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut
open Wave (dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The complex extension of a real function on `J × ℝ³` by zero to all times. -/
def lift {J : Time.Domain} (φ : J × Space → ℝ) (z : ℝ × Space) : ℂ := (ext φ z : ℂ)

theorem lift_incl {J : Time.Domain} (φ : J × Space → ℝ) (q : J × Space) :
    lift φ (incl q) = (φ q : ℂ) := congrArg _ (ext_incl φ q)

/-- On real scalars the Hermitian length of the complexification is the one of the scalar. -/
theorem herm_lift {M : Type*} (a : (M → ℝ) → M → ℝ) (φ : M → ℝ) :
    herm a (fun q => (φ q : ℂ)) = herm a φ := rfl

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ}

theorem lift_smooth {φ : W.J × Space → ℝ} (hφ : SmoothScalar A φ) :
    ContDiffOn ℝ ∞ (lift φ) (strip W.a W.b) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (ext_smooth hφ).smooth

section Operators

variable {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) {φ : W.J × Space → ℝ}
  (h : ∀ q, f (incl q) = (φ q : ℂ)) (q : W.J × Space)
include h

theorem real_parts : (fun q : W.J × Space => (f (incl q)).re) = φ ∧
    (fun q : W.J × Space => (f (incl q)).im) = fun _ => 0 :=
  ⟨funext fun q => by rw [h,Complex.ofReal_re],funext fun q => by rw [h,Complex.ofReal_im]⟩

include hf

/-- The frame derivatives. -/
theorem real_frame (p : Fin 3) : D.frameD p f (incl q) = ((D.setting W).d φ q p : ℂ) := by
  obtain ⟨h₁,h₂⟩ := D.d_parts hf p
  obtain ⟨e₁,e₂⟩ := real_parts h
  have k₁ := congrFun h₁ q
  have k₂ := congrFun h₂ q
  simp only [e₁] at k₁
  simp only [e₂] at k₂
  refine Complex.ext ?_ ?_
  · exact k₁.symm
  · exact k₂.symm.trans (congrFun (d_eq_zero (D.setting W) (constant_support 0 q)) p)

variable (hc : D.Cut W lam K)
include hc

/-- The normal derivative. -/
theorem real_vel : hc.normal.vel f (incl q) = ((D.setting W).T φ q : ℂ) := by
  obtain ⟨h₁,h₂⟩ := hc.T_parts hf
  obtain ⟨e₁,e₂⟩ := real_parts h
  rw [e₁] at h₁
  rw [e₂] at h₂
  refine Complex.ext (congrFun h₁ q).symm ((congrFun h₂ q).symm.trans
    (T_eq_zero (D.setting W) (constant_support 0 q)))

/-- The wave operator. -/
theorem real_wave : hc.normal.wave f (incl q) = ((D.setting W).box φ q : ℂ) := by
  obtain ⟨h₁,h₂⟩ := hc.box_parts hf
  obtain ⟨e₁,e₂⟩ := real_parts h
  rw [e₁] at h₁
  rw [e₂,box_constant] at h₂
  exact Complex.ext (congrFun h₁ q).symm ((congrFun h₂ q).symm.trans rfl)

end Operators

end Curvature.ProductSlab
