import Curvature.Optical.PhaseSlab.RoundHessian

/-!
# Product rules for angular derivatives

For `st:geometry-scope:phase-values`. First derivatives of products and inverses are taken along
curves on the sphere. The round Hessian of a product of two functions is the chain rule for the
quadratic form `2xy`.
-/

open Filter Set Module Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt)
open Dispersive (angularD line line_zero line_deriv angularD_of_line)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : Sphere}

local notation "Smooth∞" f => ContMDiffAt (𝓡 2) 𝓘(ℝ,_) ∞ f θ

theorem angularD_smul {c : Sphere → ℝ} {Y : Sphere → F}
    (hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) c θ) (hY : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) Y θ)
    (v : planeAt θ) : angularD (fun ν => c ν • Y ν) θ v =
      c θ • angularD Y θ v + angularD c θ v • Y θ := by
  refine angularD_of_line (hc.smul hY) ?_
  have h := (line_deriv hc v).fun_smul (line_deriv hY v)
  rwa [line_zero] at h

theorem angularD_inv {c : Sphere → ℝ} (hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) c θ) (h0 : c θ ≠ 0)
    (v : planeAt θ) : angularD (fun ν => (c ν)⁻¹) θ v = -((c θ ^ 2)⁻¹ * angularD c θ v) := by
  have h : HasDerivAt (fun x : ℝ => x⁻¹) (-(c θ ^ 2)⁻¹) (c θ) := hasDerivAt_inv h0
  have hd := Dispersive.angularD_comp (A := fun x : ℝ => x⁻¹) h.differentiableAt hc v
  change angularD (fun ν => (c ν)⁻¹) θ v = _ at hd
  rw [hd,h.hasFDerivAt.fderiv]
  change angularD c θ v * -(c θ ^ 2)⁻¹ = _
  ring

theorem angularD_sub_const {Y : Sphere → F} (hY : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) Y θ) (a : F)
    (v : planeAt θ) : angularD (fun ν => Y ν - a) θ v = angularD Y θ v :=
  angularD_of_line (hY.sub mdifferentiableAt_const) ((line_deriv hY v).sub_const a)

/-- The form `2xy` on the plane. -/
private def cross : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.snd ℝ ℝ ℝ) (.fst ℝ ℝ ℝ)

private theorem cross_apply (x y : ℝ × ℝ) : cross x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- First and second angular derivatives of a product. -/
theorem angular_mul {f g : Sphere → ℝ} (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f θ)
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ g θ) (v e : planeAt θ) :
    angularD (fun ν => f ν * g ν) θ v = f θ * angularD g θ v + g θ * angularD f θ v ∧
    roundH (fun ν => f ν * g ν) θ v e = f θ * roundH g θ v e + g θ * roundH f θ v e +
      (angularD f θ v * angularD g θ e + angularD g θ v * angularD f θ e) := by
  have hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ × ℝ) ∞ (fun ν => (f ν,g ν)) θ := hf.prodMk_space hg
  have hs (x y : ℝ × ℝ) : cross x y = cross y x := by rw [cross_apply,cross_apply]; ring
  have hq := angular_quad hs hz v e
  have hm : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => f ν * g ν) θ := hf.mul hg
  have he : (fun ν => cross (f ν,g ν) (f ν,g ν)) =
      fun ν => ((2:ℝ) • ContinuousLinearMap.id ℝ ℝ) (f ν * g ν) := funext fun ν => by
    rw [cross_apply]
    change f ν * g ν + g ν * f ν = 2 * (f ν * g ν)
    ring
  have h1 (w : planeAt θ) : (angularD (fun ν => (f ν,g ν)) θ w).1 = angularD f θ w :=
    (angularD_clm (.fst ℝ ℝ ℝ) hz w).symm
  have h2 (w : planeAt θ) : (angularD (fun ν => (f ν,g ν)) θ w).2 = angularD g θ w :=
    (angularD_clm (.snd ℝ ℝ ℝ) hz w).symm
  have h3 : (roundH (fun ν => (f ν,g ν)) θ v e).1 = roundH f θ v e :=
    (roundH_clm (.fst ℝ ℝ ℝ) hz v e).symm
  have h4 : (roundH (fun ν => (f ν,g ν)) θ v e).2 = roundH g θ v e :=
    (roundH_clm (.snd ℝ ℝ ℝ) hz v e).symm
  rw [he,angularD_clm _ hm,roundH_clm _ hm,cross_apply,cross_apply,cross_apply,h1,h2,h1,h2,h3,
    h4] at hq
  obtain ⟨ha,hb⟩ := hq
  change 2 * angularD (fun ν => f ν * g ν) θ v = _ at ha
  change 2 * roundH (fun ν => f ν * g ν) θ v e = _ at hb
  constructor
  · linarith
  · linarith

end Curvature.Optical.PhaseSlab
