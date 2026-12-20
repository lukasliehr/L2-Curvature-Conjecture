import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The induced tangent norm and the sphere chain rule

Part 12, Lemma 81.4 (`st:fm116-1:arc`). The tangent space is the manifold
tangent space. Its length is the norm after applying the differential of
the inclusion into the ambient inner product space.
-/

open Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2 + 1)]
local notation "S" => sphere (0 : E) 1

/-- Differential of the sphere inclusion, with its vector-space target
identified with its own tangent space. -/
def tangentIncl (x : S) : TangentSpace (𝓡 2) x →L[ℝ] E :=
  mfderiv (𝓡 2) 𝓘(ℝ, E) (Subtype.val : S → E) x

theorem tangentIncl_injective (x : S) : Function.Injective (tangentIncl x) :=
  mfderiv_coe_sphere_injective (n := 2) x

theorem tangentIncl_range (x : S) : (tangentIncl x).range = (ℝ ∙ (x : E))ᗮ :=
  range_mfderiv_coe_sphere (n := 2) x

/-- Manifold velocity with respect to the ordinary real parameter. -/
def sphereVelocity (c : ℝ → S) (t : ℝ) : TangentSpace (𝓡 2) (c t) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t (1 : ℝ)

theorem sphere_curve_contMDiff {c : ℝ → S} {k : ℕ∞ω}
    (hc : ContDiff ℝ k (fun t ↦ (c t : E))) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) k c :=
  hc.contMDiff.codRestrict_sphere (n := 2) (fun t ↦ (c t).property)

section

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chain rule along the sphere, with a vector-space target. -/
theorem deriv_comp_sphere {c : ℝ → S} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c)
    {f : S → F} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) 1 f) (t : ℝ) :
    deriv (f ∘ c) t = (mfderiv (𝓡 2) 𝓘(ℝ, F) f (c t) (sphereVelocity c t) : F) := by
  have h := mfderiv_comp_apply t ((hf (c t)).mdifferentiableAt one_ne_zero)
    ((hc t).mdifferentiableAt one_ne_zero) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h
  exact fderiv_apply_one_eq_deriv.symm.trans h

theorem tangentIncl_velocity {c : ℝ → S} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c)
    (t : ℝ) : tangentIncl (c t) (sphereVelocity c t) = deriv (fun s ↦ (c s : E)) t :=
  (deriv_comp_sphere hc contMDiff_coe_sphere t).symm

/-- The oriented endpoint increment is the integral of the differential
on the velocity. The formula includes a zero-length interval. -/
theorem integral_sphere_differential [CompleteSpace F] {c : ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c)
    {f : S → F} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) 1 f) (a b : ℝ) :
    (∫ t in a..b, (mfderiv (𝓡 2) 𝓘(ℝ, F) f (c t) (sphereVelocity c t) : F)) =
      f (c b) - f (c a) := by
  have h := contMDiff_iff_contDiff.mp (hf.comp hc)
  simp_rw [← deriv_comp_sphere hc hf]
  exact intervalIntegral.integral_deriv_eq_sub' (f ∘ c) rfl
    (fun t _ ↦ h.differentiable one_ne_zero t) (h.continuous_deriv le_rfl).continuousOn

end

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fact (finrank ℝ F = 2 + 1)]

/-- Ambient derivative of a sphere path after applying a sphere map. -/
theorem deriv_sphere_map {c : ℝ → S} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c)
    {f : S → sphere (0 : F) 1} (hf : ContMDiff (𝓡 2) (𝓡 2) 1 f) (t : ℝ) :
    deriv (fun s ↦ (f (c s) : F)) t =
      tangentIncl (f (c t)) (mfderiv (𝓡 2) (𝓡 2) f (c t) (sphereVelocity c t)) := by
  have h := mfderiv_comp_apply t ((hf (c t)).mdifferentiableAt one_ne_zero)
    ((hc t).mdifferentiableAt one_ne_zero) (1 : ℝ)
  exact (tangentIncl_velocity (hf.comp hc) t).symm.trans
    (congrArg (tangentIncl (f (c t))) h)

end Curvature.Angular
