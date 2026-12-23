import Curvature.Initial.SelectedPerturbation.Flat
import Curvature.Optical.PhaseSlab.AngularObjects

/-!
# The round Hessian of linear functions

For the flat model `st:geometry-scope:flat` and the short arcs. The Hessian on `𝕊²` commutes with
linear maps of the values, and the inclusion has the Hessian `-⟪v,e⟫ω`. Hence the Hessian of
`ω ↦ ⟪x,ω⟫` is `-⟪x,ω⟫σ`. The connection itself is the tangential projection of the Euclidean
derivative by `Initial.RoundConnection.projected`.
-/

open Filter Set Module Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt identifyPlane tangentIncl)
open Dispersive (angularD angularD_apply angularD_comp)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : Sphere → F} {θ : Sphere}

/-- The round Hessian commutes with a linear map of the values. -/
theorem roundH_clm (L : F →L[ℝ] G) (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (v e : planeAt θ) :
    roundH (fun ν => L (f ν)) θ v e = L (roundH f θ v e) := by
  have h := Initial.AngularChain.second_at (A := L) L.contDiff.contDiffAt hf v e
  have h1 : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  rw [h1,fderiv_fun_const,Pi.zero_apply,zero_apply,zero_apply,zero_add] at h
  exact h

theorem angularD_clm (L : F →L[ℝ] G) (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (v : planeAt θ) :
    angularD (fun ν => L (f ν)) θ v = L (angularD f θ v) :=
  (angularD_comp L.differentiableAt (hf.mdifferentiableAt (by simp)) v).trans
    (by rw [L.fderiv])

/-- Two bilinear maps on the plane agree if they agree on unit vectors. -/
theorem plane_ext {B B' : planeAt θ →L[ℝ] planeAt θ →L[ℝ] F}
    (h : ∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → B v e = B' v e) : B = B' := by
  have hs (v : planeAt θ) : ∃ (c : ℝ) (w : planeAt θ), ‖w‖ = 1 ∧ v = c • w := by
    by_cases hv : v = 0
    · exact ⟨0,planeBasis θ 0,(planeBasis θ).norm_eq_one 0,by rw [hv,zero_smul]⟩
    · exact ⟨‖v‖,‖v‖⁻¹ • v,norm_smul_inv_norm hv,by
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]⟩
  ext v e
  obtain ⟨c,w,hw,rfl⟩ := hs v
  obtain ⟨d,z,hz,rfl⟩ := hs e
  simp only [map_smul,smul_apply,h w z hw hz]

theorem position_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun ν : Sphere => (ν : Space)) :=
  contMDiff_coe_sphere (n := 2)

/-- The differential of the inclusion is the inclusion of the plane. -/
theorem angularD_position (v : planeAt θ) :
    angularD (fun ν : Sphere => (ν : Space)) θ v = v := by
  obtain ⟨u,rfl⟩ := (identifyPlane θ).surjective v
  exact angularD_apply _ θ u

/-- The Hessian of the inclusion is `-⟪v,e⟫ω`. -/
theorem roundH_position (v e : planeAt θ) :
    roundH (fun ν : Sphere => (ν : Space)) θ v e = -(⟪v,e⟫ • (θ : Space)) := by
  refine PiLp.ext fun i => ?_
  have h := roundH_clm (EuclideanSpace.proj (𝕜 := ℝ) i) (position_smooth θ) v e
  have hc : roundH (fun ν : Sphere => (ν : Space) i) θ = -((θ : Space) i • round θ) :=
    plane_ext fun v e hv he => (Initial.SelectedPerturbation.hessian v e hv he i).trans rfl
  change roundH (fun ν : Sphere => (ν : Space) i) θ v e = _ at h
  rw [hc] at h
  change _ = -(⟪v,e⟫ * (θ : Space) i)
  rw [mul_comm]
  exact h.symm

/-- The Hessian of `ω ↦ ⟪x,ω⟫` is `-⟪x,ω⟫σ`. -/
theorem roundH_linear (x : Space) (v e : planeAt θ) :
    roundH (fun ν : Sphere => ⟪x,(ν : Space)⟫) θ v e = -(⟪v,e⟫ * ⟪x,(θ : Space)⟫) := by
  have h := roundH_clm (innerSL ℝ x) (position_smooth θ) v e
  rw [roundH_position] at h
  refine h.trans ?_
  rw [map_neg,map_smul]
  rfl

theorem angularD_linear (x : Space) (v : planeAt θ) :
    angularD (fun ν : Sphere => ⟪x,(ν : Space)⟫) θ v = ⟪x,(v : Space)⟫ := by
  have h := angularD_clm (innerSL ℝ x) (position_smooth θ) v
  rwa [angularD_position] at h

/-- An orthonormal basis of space which starts with a given unit vector. -/
theorem exists_adapted (θ : Sphere) : ∃ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = θ := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).restrict fun _ => (θ : Space)) := by
    refine ⟨fun _ => norm_eq_of_mem_sphere θ,fun i k hik => ?_⟩
    exact absurd (Subtype.ext ((mem_singleton_iff.mp i.2).trans (mem_singleton_iff.mp k.2).symm)) hik
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b,hb 0 rfl⟩

end Curvature.Optical.PhaseSlab
