import Curvature.Initial.ScalarPackets.Basic
import Curvature.Sobolev.Duality

/-!
# Conjugate reflection on bounded frequency inputs

Lemma `st:scalar-assembly:signs`. Use the conjugate isometry
on the stored coordinates at Sobolev order zero. The same
frequency ball or band is valid for both classes. Multiplication
by the radius is defined on the entire bounded-frequency domain,
including functions supported near the origin.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate
noncomputable section

namespace Curvature.Initial.ScalarSigns
open Angular (Sphere Space)
open ScalarAssembly (radius radius_pos support BallSupport extended)
open Bounds (D)
open Sobolev (Hs)
open FIO (Scalar)

def reflectL2 : Scalar ≃ₗᵢ⋆[ℂ] Scalar :=
  ((Hs.store 0 3 ℂ).symm.trans (Hs.scalarConj 0 3)).trans (Hs.store 0 3 ℂ)

theorem reflectL2_ae (f : Scalar) :
    ⇑(reflectL2 f) =ᵐ[volume] fun ξ => conj (f (-ξ)) := by
  let v : Hs 0 3 ℂ := ⟨f⟩
  change ⇑(Hs.scalarConj 0 3 v).stored =ᵐ[volume] fun ξ => conj (v.stored (-ξ))
  filter_upwards [Hs.scalarConj_frequency v] with ξ h
  simpa only [Hs.frequency,neg_zero,Real.rpow_zero,one_smul] using h

theorem reflectL2_involutive : Function.Involutive reflectL2 := by
  intro f
  apply Lp.ext
  have hn := Measure.measurePreserving_neg (volume : Measure Space)
  filter_upwards [reflectL2_ae (reflectL2 f),hn.quasiMeasurePreserving.ae_eq_comp
    (reflectL2_ae f)] with ξ he h
  simp only [Function.comp_apply,neg_neg] at h
  rw [he,h,starRingEnd_self_apply]

theorem support_reflect {f : D} {R : ℝ} (hf : BallSupport f R) :
    ∀ᵐ ξ ∂volume, R < ‖ξ‖ → reflectL2 f.val ξ = 0 := by
  have hn := Measure.measurePreserving_neg (volume : Measure Space)
  filter_upwards [reflectL2_ae f.val,hn.quasiMeasurePreserving.ae hf] with ξ he ha hξ
  rw [he,ha (by simpa only [norm_neg] using hξ),map_zero]

def reflect (f : D) : D :=
  ⟨reflectL2 f.val,radius f,radius_pos f,support_reflect (support f)⟩

theorem reflect_ae (f : D) : ⇑(reflect f).val =ᵐ[volume] fun ξ => conj (f.val (-ξ)) :=
  reflectL2_ae f.val

theorem reflect_twice (f : D) : reflect (reflect f) = f := Subtype.ext (reflectL2_involutive f.val)

theorem norm_reflect (f : D) : ‖(reflect f).val‖ = ‖f.val‖ := reflectL2.norm_map _

theorem ball {R : ℝ} {f : D} (h : BallSupport f R) : BallSupport (reflect f) R :=
  support_reflect h

theorem band {Λ B : ℝ} {f : D} (h : f ∈ ScalarAssembly.band Λ B) :
    reflect f ∈ ScalarAssembly.band Λ B := by
  have hn := Measure.measurePreserving_neg (volume : Measure Space)
  change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → f.val ξ = 0 at h
  filter_upwards [reflect_ae f,hn.quasiMeasurePreserving.ae h] with ξ he ha hξ
  rw [he,ha (by simpa only [norm_neg] using hξ),map_zero]

theorem radial_mem (f : D) : MemLp (Bounds.radial f.val) 2 volume := by
  refine MemLp.of_le_mul (c := radius f) (Lp.memLp f.val)
    (measurable_norm.aestronglyMeasurable.smul (Lp.memLp f.val).1) ?_
  filter_upwards [support f] with ξ hs
  rw [Bounds.radial,norm_smul,norm_norm]
  rcases le_or_gt ‖ξ‖ (radius f) with h|h
  · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [hs h,norm_zero,mul_zero,mul_zero]

def timesRadius : D →ₗ[ℂ] D :=
  let i : D →ₗ[ℂ] Bounds.radiusDomain :=
    Submodule.inclusion (show D ≤ Bounds.radiusDomain from fun f hf => radial_mem ⟨f,hf⟩)
  (Bounds.radius.comp i).codRestrict D fun f => by
    refine ⟨radius f,radius_pos f,?_⟩
    filter_upwards [Bounds.radius_ae (i f),support f] with ξ he ha hξ
    exact he.trans (by change ‖ξ‖ • f.val ξ = 0; rw [ha hξ,smul_zero])

theorem timesRadius_ae (f : D) :
    ⇑(timesRadius f).val =ᵐ[volume] Bounds.radial f.val :=
  (radial_mem f).coeFn_toLp

theorem radius_commute (f : D) : timesRadius (reflect f) = reflect (timesRadius f) := by
  apply Subtype.ext
  apply Lp.ext
  have hn := Measure.measurePreserving_neg (volume : Measure Space)
  filter_upwards [timesRadius_ae (reflect f),reflect_ae (timesRadius f),reflect_ae f,
    hn.quasiMeasurePreserving.ae_eq_comp (timesRadius_ae f)] with ξ h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁,h₂,h₄,Bounds.radial,Bounds.radial,h₃,norm_neg,Complex.real_smul,Complex.real_smul,
    map_mul,Complex.conj_ofReal]

theorem weighted_norm_eq (f : D) :
    ‖(timesRadius (reflect f)).val‖ = ‖(timesRadius f).val‖ := by
  rw [radius_commute,norm_reflect]

theorem radial_norm_eq (f : D) :
    extended (Bounds.radial (reflect f).val) = extended (Bounds.radial f.val) := by
  rw [extended,extended,← eLpNorm_congr_ae (timesRadius_ae (reflect f)),
    ← eLpNorm_congr_ae (timesRadius_ae f),← Lp.enorm_def,← Lp.enorm_def,
    ← ofReal_norm,← ofReal_norm,weighted_norm_eq]

end Curvature.Initial.ScalarSigns
