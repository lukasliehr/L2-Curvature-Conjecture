import Curvature.Angular.CrossMap.Jacobian
import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Measure.ParameterDerivatives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Phase integrals in Cartesian frequency variables

Lemma 63.17 (`st:fd085-1:differentiate`). The angular coordinate
is Borel on the full frequency space. Its arbitrary value at zero
is immaterial because the integrand there is defined as zero.
-/

open Filter MeasureTheory Metric Set
open scoped Real Manifold ContDiff Topology
noncomputable section

namespace Curvature.Initial.Differentiate
open Angular (Sphere Space)
open Sobolev (axis)

private def unitValue (ξ : Space) :=
  if ξ = 0 then axis (0 : Fin 3) else ‖ξ‖⁻¹ • ξ

def unit (ξ : Space) : Sphere :=
  ⟨unitValue ξ,by
    rw [mem_sphere_zero_iff_norm,unitValue]
    split
    · exact Sobolev.norm_axis _
    · rename_i h
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem unit_apply {ξ : Space} (h : ξ ≠ 0) : (unit ξ).val = ‖ξ‖⁻¹ • ξ :=
  if_neg h

theorem unit_measurable : Measurable unit := by
  have hm : Measurable unitValue :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      (measurable_id.norm.inv.smul measurable_id)
  exact hm.subtype_mk

def normalization : ℝ := (2*π)^(-(3:ℝ)/2)

def integrand (p : Space × Sphere → ℝ) (b : Space × Sphere → ℂ) (h : Space → ℂ)
    (x ξ : Space) : ℂ :=
  if ξ = 0 then 0 else
    Complex.exp (Complex.I * (‖ξ‖:ℂ) * (p (x,unit ξ) : ℂ)) * b (x,unit ξ) * h ξ

def T (p : Space × Sphere → ℝ) (b : Space × Sphere → ℂ) (h : Space → ℂ) (x : Space) :=
  normalization • ∫ ξ, integrand p b h x ξ

def radial (h : Space → ℂ) (ξ : Space) := (‖ξ‖:ℂ) * h ξ

def partialX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (f : Space × Sphere → E) (z : Space × Sphere) :=
  fderiv ℝ (fun x => f (x,z.2)) z.1 (axis j)

def leading (p : Space × Sphere → ℝ) (b : Space × Sphere → ℂ) (j : Fin 3)
    (z : Space × Sphere) := b z * Complex.ofReal (partialX j p z)

theorem integrand_congr (p : Space × Sphere → ℝ) (b : Space × Sphere → ℂ)
    {h k : Space → ℂ} (he : h =ᵐ[volume] k) (x : Space) :
    integrand p b h x =ᵐ[volume] integrand p b k x := by
  filter_upwards [he] with ξ hξ
  simp only [integrand,hξ]

theorem congr (p : Space × Sphere → ℝ) (b : Space × Sphere → ℂ)
    {h k : Space → ℂ} (he : h =ᵐ[volume] k) : T p b h = T p b k :=
  funext fun x => congrArg (normalization • ·) (integral_congr_ae (integrand_congr p b he x))

end Curvature.Initial.Differentiate
