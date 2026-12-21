import Curvature.Initial.Differentiate.Basic
import Curvature.Optical.PreparedInitial.Spatial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Spatial derivatives of the phase kernel

Lemma 63.17 (`st:fd085-1:differentiate`). The two amplitudes in
the derivative are again smooth on the spatial and angular product.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real Manifold ContDiff Topology
noncomputable section

namespace Curvature.Initial.Differentiate
open Angular (Sphere Space)
open Sobolev (axis)

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {p : Space × Sphere → ℝ} {b : Space × Sphere → ℂ}
    {h : Space → ℂ} {R : ℝ}

theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → E} (hf : ContMDiff M 𝓘(ℝ,E) ∞ f) (j : Fin 3) :
    ContMDiff M 𝓘(ℝ,E) ∞ (partialX j f) :=
  (Optical.PreparedInitial.spatial hf).clm_apply contMDiff_const

theorem leading_smooth (hp : ContMDiff M 𝓘(ℝ,ℝ) ∞ p) (hb : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (j : Fin 3) : ContMDiff M 𝓘(ℝ,ℂ) ∞ (leading p b j) := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ × ℝ => z.1 * (z.2 : ℂ)) :=
    contDiff_fst.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact hc.contMDiff.comp (hb.prodMk_space (partial_smooth hp j))

theorem slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → E} (hf : ContMDiff M 𝓘(ℝ,E) ∞ f) (θ : Sphere) :
    ContDiff ℝ ∞ (fun x => f (x,θ)) := by
  have hi : ContMDiff 𝓘(ℝ,Space) M ∞ (fun x : Space => (x,θ)) :=
    contMDiff_id.prodMk contMDiff_const
  exact (hf.comp hi).contDiff

theorem integrand_smooth (hp : ContMDiff M 𝓘(ℝ,ℝ) ∞ p) (hb : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (h : Space → ℂ) (ξ : Space) : ContDiff ℝ ∞ (fun x => integrand p b h x ξ) := by
  by_cases hz : ξ = 0
  · simp [integrand,hz]
    exact contDiff_const
  simp only [integrand,if_neg hz]
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (slice hp (unit ξ)))).cexp.mul
    (slice hb (unit ξ))).mul contDiff_const

theorem pointwise (hp : ContMDiff M 𝓘(ℝ,ℝ) ∞ p) (hb : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (h : Space → ℂ) (j : Fin 3) (x ξ : Space) :
    Fourier.partialValue (integrand p b h) (axis j) x ξ =
      Complex.I * integrand p (leading p b j) (radial h) x ξ +
        integrand p (partialX j b) h x ξ := by
  by_cases hz : ξ = 0
  · simp [Fourier.partialValue,integrand,hz]
  let c : ℝ → Space := fun t => x + t • axis j
  have hd : HasDerivAt (fun t => p (c t,unit ξ)) (partialX j p (x,unit ξ)) 0 :=
    ((slice hp (unit ξ)).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have db : HasDerivAt (fun t => b (c t,unit ξ)) (partialX j b (x,unit ξ)) 0 :=
    ((slice hb (unit ξ)).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have he : HasDerivAt (fun t => integrand p b h (c t) ξ)
      (Fourier.partialValue (integrand p b h) (axis j) x ξ) 0 :=
    ((integrand_smooth hp hb h ξ).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have hg := (((hd.ofReal_comp.const_mul (Complex.I * (‖ξ‖:ℂ))).cexp.mul db).mul_const (h ξ))
  simp only [integrand,if_neg hz] at he ⊢
  refine (he.unique hg).trans ?_
  simp only [c,leading,radial,zero_smul,add_zero]
  ring

end Curvature.Initial.Differentiate
