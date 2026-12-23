import Curvature.AngularCutoff.Chord
import Curvature.Optical.Alignment.Isometries

/-!
# Pointwise conditions from an isometry

The algebra of Lemma `st:fd115-3:dispersive` at one point. Let `Q` be a linear isometry onto the
tangent space of the slice with error `δ` at every angle. With `dN = Q + E` the Gram form differs
from the round metric by `g(Qv,Ew) + g(Ev,Qw) + g(Ev,Ew)`, at most `(2δ+δ²)|v||w|`. Integration of
`d(N-Qω)` along the shortest great circle bounds the error of a chord by `(π/2)δ|ω-ν|`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt greatCircle greatCircle_hasDerivAt roundAngle roundAngle_mem
  exists_arc_direction)
open AngularCutoff.Rotation (angular_difference angular_linear differential_eq radial_extension
  velocity velocity_mem velocity_norm)
open Coarea (vectorLength)
open Dispersive (angularD angularLength le_angularLength angularLength_nonneg vectorLength_nonneg)
open Initial.Coercivity (radial radial_unit)
open PhaseSlab.SliceTangent (form)

/-- The mean value inequality along the shortest great circle. -/
theorem sphere_increment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F}
    {δ : ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 f)
    (hd : ∀ (w : Sphere) (v : planeAt w), ‖angularD f w v‖ ≤ δ * ‖v‖) (x y : Sphere) :
    ‖f y - f x‖ ≤ δ * roundAngle x y := by
  haveI : Fact (finrank ℝ Space = 3) := ⟨by simp⟩
  obtain ⟨e,he,ho,hy⟩ := exists_arc_direction x y
  have hr (w : Sphere) : HasFDerivAt (f ∘ radial) (fderiv ℝ (f ∘ radial) w.val) w.val :=
    ((radial_extension (by simp) (hf w)).differentiableAt one_ne_zero).hasFDerivAt
  have h (r : ℝ) : HasDerivAt (fun r => f (greatCircle x e he ho r))
      (fderiv ℝ (f ∘ radial) (greatCircle x e he ho r).val (velocity x e r)) r := by
    have h' := (hr (greatCircle x e he ho r)).comp_hasDerivAt r
      (greatCircle_hasDerivAt x e he ho r)
    refine h'.congr_of_eventuallyEq (.of_forall fun t => ?_)
    change _ = f (radial (greatCircle x e he ho t).val)
    rw [radial_unit]
  have hb (r : ℝ) :
      ‖fderiv ℝ (f ∘ radial) (greatCircle x e he ho r).val (velocity x e r)‖ ≤ δ := by
    have h' := hd (greatCircle x e he ho r) ⟨_,velocity_mem he ho r⟩
    rw [differential_eq (hf _)] at h'
    refine h'.trans_eq ?_
    change δ * ‖velocity x e r‖ = δ
    rw [velocity_norm he ho,mul_one]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ => (h r).hasDerivWithinAt) (fun r _ => hb r) (roundAngle x y)
      (right_mem_Icc.mpr (roundAngle_mem x y).1)
  have h₀ : greatCircle x e he ho 0 = x := Subtype.ext (by simp [greatCircle])
  have h₁ : greatCircle x e he ho (roundAngle x y) = y := Subtype.ext hy
  rwa [h₀,h₁,sub_zero] at hm

variable {g : BilinearField 𝓘(ℝ,Space) Space} {x : Space} {Q : Space →L[ℝ] Space}
    (hQ : ∀ u w, form g x (Q u) (Q w) = ⟪u,w⟫)
include hQ

/-- An isometry of the Euclidean space into the tangent space is onto, and its inverse carries the
metric to the Euclidean one. -/
theorem isometry_inverse : ∃ R : Space →L[ℝ] Space, (∀ u, R (Q u) = u) ∧
    ∀ u w, form g x u w = ⟪R u,R w⟫ := by
  have hi : Function.Injective Q.toLinearMap := by
    refine (injective_iff_map_eq_zero Q.toLinearMap).mpr fun u hu => ?_
    have h := hQ u u
    rw [show Q u = 0 from hu,map_zero] at h
    exact inner_self_eq_zero.mp h.symm
  let e := (LinearEquiv.ofInjectiveEndo Q.toLinearMap hi).toContinuousLinearEquiv
  have he (u : Space) : e u = Q u := rfl
  have h₁ (u : Space) : Q (e.symm u) = u := e.apply_symm_apply u
  refine ⟨e.symm,fun u => ?_,fun u w => ?_⟩
  · rw [← he]
    exact e.symm_apply_apply u
  · have h := hQ (e.symm u) (e.symm w)
    rw [h₁,h₁] at h
    exact h

variable {N : Sphere → Space} {δ : ℝ} (hd : ∀ θ, alignmentError g x N Q θ ≤ δ)
include hd

/-- The Gram form of the angular derivatives. -/
theorem gram_error (hδ : 0 ≤ δ) (θ : Sphere) (v w : planeAt θ) :
    |form g x (angularD N θ v) (angularD N θ w) - ⟪v,w⟫| ≤ (2*δ+δ^2) * ‖v‖ * ‖w‖ := by
  obtain ⟨R,h₁,h₂⟩ := isometry_inverse hQ
  have he (v : planeAt θ) : ‖R (angularD N θ v) - v.val‖ ≤ δ * ‖v‖ := by
    have h := le_angularLength (g := g) (p := x)
      (angularD N θ - Q.comp (planeAt θ).subtypeL) v
    have h₃ : vectorLength g (p := x) (angularD N θ v - Q v.val) =
        ‖R (angularD N θ v) - v.val‖ := by
      refine (congrArg Real.sqrt (h₂ _ _)).trans ?_
      rw [← norm_eq_sqrt_real_inner,map_sub,h₁]
    refine h₃.symm.trans_le (h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact (le_add_of_nonneg_left (vectorLength_nonneg _)).trans (hd θ)
  let a := R (angularD N θ v) - v.val
  let b := R (angularD N θ w) - w.val
  have h : form g x (angularD N θ v) (angularD N θ w) - ⟪v,w⟫ =
      ⟪v.val,b⟫ + ⟪a,w.val⟫ + ⟪a,b⟫ := by
    rw [h₂,Submodule.coe_inner,show R (angularD N θ v) = v.val + a by simp [a],
      show R (angularD N θ w) = w.val + b by simp [b],inner_add_left,inner_add_right,
      inner_add_right]
    ring
  have ha : ‖a‖ ≤ δ * ‖v‖ := he v
  have hb : ‖b‖ ≤ δ * ‖w‖ := he w
  have hv : ‖v.val‖ = ‖v‖ := rfl
  have hw : ‖w.val‖ = ‖w‖ := rfl
  rw [h]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)))
      (abs_real_inner_le_norm _ _)).trans ?_)
  rw [hv,hw]
  have h₃ := mul_le_mul_of_nonneg_left hb (norm_nonneg v)
  have h₄ := mul_le_mul_of_nonneg_right ha (norm_nonneg w)
  have h₅ := mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hδ (norm_nonneg v))
  calc _ ≤ ‖v‖ * (δ * ‖w‖) + δ * ‖v‖ * ‖w‖ + δ * ‖v‖ * (δ * ‖w‖) := by linarith
    _ = _ := by ring

/-- The chords of the unit normals. -/
theorem chord_error (hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 N) (hδ : 0 ≤ δ) (θ ν : Sphere) :
    (1 - π/2*δ) * ‖θ.val - ν.val‖ ≤ vectorLength g (p := x) (N θ - N ν) ∧
      vectorLength g (p := x) (N θ - N ν) ≤ (1 + π/2*δ) * ‖θ.val - ν.val‖ := by
  obtain ⟨R,h₁,h₂⟩ := isometry_inverse hQ
  have hR (u : Space) : vectorLength g (p := x) u = ‖R u‖ :=
    (congrArg Real.sqrt (h₂ u u)).trans (norm_eq_sqrt_real_inner _).symm
  let f (θ : Sphere) : Space := R (N θ) - ContinuousLinearMap.id ℝ Space θ.val
  have hRN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 fun θ => R (N θ) := R.contDiff.contMDiff.comp hN
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 f :=
    hRN.sub ((ContinuousLinearMap.id ℝ Space).contDiff.contMDiff.comp contMDiff_coe_sphere)
  have hdf (θ : Sphere) (v : planeAt θ) : ‖angularD f θ v‖ ≤ δ * ‖v‖ := by
    have h₃ : angularD f θ v = R (angularD N θ v) - v.val :=
      (angular_difference (ContinuousLinearMap.id ℝ Space) (hRN θ) v).trans
        (congrArg (· - v.val) (angular_linear R (hN θ) v))
    have h := le_angularLength (g := g) (p := x)
      (angularD N θ - Q.comp (planeAt θ).subtypeL) v
    have h₄ : vectorLength g (p := x) (angularD N θ v - Q v.val) = ‖angularD f θ v‖ := by
      rw [hR,map_sub,h₁,h₃]
    refine h₄.symm.trans_le (h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact (le_add_of_nonneg_left (vectorLength_nonneg _)).trans (hd θ)
  have hs := (sphere_increment hf hdf ν θ).trans
    (mul_le_mul_of_nonneg_left (AngularCutoff.Chord.angle_le ν θ) hδ)
  have he : R (N θ - N ν) = (θ.val - ν.val) + (f θ - f ν) := by
    change _ = (θ.val - ν.val) + ((R (N θ) - θ.val) - (R (N ν) - ν.val))
    rw [map_sub]
    abel
  rw [hR,he]
  have h₅ := norm_add_le (θ.val - ν.val) (f θ - f ν)
  have h₆ := norm_sub_le ((θ.val - ν.val) + (f θ - f ν)) (f θ - f ν)
  rw [add_sub_cancel_right] at h₆
  constructor <;> linarith

end Curvature.Optical.Alignment
