import Curvature.LowReference.Export.Clock
import Curvature.Optical.RayChart.Dispersive
import Curvature.Optical.SignedPhase.Sign
import Curvature.Registration.ReferenceSlab.Phase

/-!
# Optical labels in Euclidean space

For definition `st:fd180-6:export`. The map `(v,ζ) ↦ vω + ζ♯` is a linear isometry of
`ℝ ⊕ T_ω^*S²` onto ℝ³, since `ζ♯ ⊥ ω`. It turns the chart `(u,d_ω u)` of a slice into the chart
`uω + ∇̸u` of a unit reference slab. The spatial gradient of a function does not depend on the sign
of the clock.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.LowReference.Export

open Angular (Sphere identifyPlane planeAt planeAt_eq planeAt_finrank tangentIncl)
open Dispersive (Target angularD)
open Harmonic (X)
open Registration (Change)

section Plane

variable (θ : Sphere)

theorem plane_perp (ζ : planeAt θ) : ⟪(θ : X),(ζ : X)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (planeAt_eq θ ▸ ζ.property)

/-- The isometry `(v,ζ) ↦ vω + ζ` of `ℝ ⊕ T_ωS²` onto ℝ³. -/
def planeLabel : Target θ ≃ₗᵢ[ℝ] X :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun z => z.fst • (θ : X) + (z.snd : X)
      map_add' := fun z w => by
        change (z.fst + w.fst) • (θ : X) + ((z.snd : X) + (w.snd : X)) = _
        rw [add_smul]
        abel
      map_smul' := fun r z => by
        change (r * z.fst) • (θ : X) + r • (z.snd : X) = r • (z.fst • (θ : X) + (z.snd : X))
        rw [smul_add,mul_smul]
      norm_map' := fun z => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖z.fst • (θ : X) + (z.snd : X)‖^2 = _
        rw [norm_add_sq_real,real_inner_smul_left,plane_perp,WithLp.prod_norm_sq_eq_of_L2,
          norm_smul,norm_eq_of_mem_sphere θ,Submodule.coe_norm]
        ring }
    (by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × planeAt θ)).finrank_eq,finrank_prod,finrank_self,
        planeAt_finrank,finrank_euclideanSpace_fin])

theorem planeLabel_apply (z : Target θ) : planeLabel θ z = z.fst • (θ : X) + (z.snd : X) := rfl

variable {θ}

/-- The round gradient included in ℝ³ is the dual of the angular differential. -/
theorem angularGradient_plane (f : Sphere → ℝ) :
    Registration.angularGradient f θ = (Dispersive.angularGradient f θ : X) := by
  have h : identifyPlane θ (gradient (𝓡 2) Coarea.Polar.roundMetric f θ) =
      Dispersive.angularGradient f θ := by
    refine ext_inner_right ℝ fun w => ?_
    obtain ⟨v,rfl⟩ := (identifyPlane θ).surjective w
    rw [Dispersive.angularGradient_pair,Dispersive.angularD_apply]
    exact Coarea.Polar.round_riemannian.toSmoothMetric.gradient_pairing f θ v
  exact congrArg Subtype.val h

/-- The optical chart of `r u`, in the form of a unit phase. -/
theorem planeLabel_raise (f : Sphere → ℝ) (r : ℝ)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) f θ) :
    r • planeLabel θ (Optical.NormalizedPhase.raiseLabel θ (WithLp.toLp 2 (f θ,angularD f θ))) =
      (r * f θ) • (θ : X) + Registration.angularGradient (fun ν => r * f ν) θ := by
  have h : Dispersive.angularGradient (fun ν => r * f ν) θ =
      r • Dispersive.angularGradient f θ := by
    rw [Dispersive.angularGradient,Dispersive.angularGradient,← map_smul]
    exact congrArg _ (Dispersive.angularD_smul r hf)
  rw [angularGradient_plane,h,planeLabel_apply]
  change r • (f θ • (θ : X) + (Dispersive.angularGradient f θ : X)) = _ +
    r • (Dispersive.angularGradient f θ : X)
  rw [smul_add,mul_smul]

end Plane

section Fields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Open extensions of a smooth function on a product in the other order of the factors. -/
theorem smooth_swap {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    {I' : ModelWithCorners ℝ E' H'} {f : M × M' → ℝ} (hf : SmoothScalar (I.prod I') f) :
    SmoothScalar (I'.prod I) fun q : M' × M => f (q.2,q.1) := by
  intro p a hp
  rw [extChartAt_prod] at hp
  obtain ⟨F,D,R⟩ := hf (p.2,p.1) (a.2,a.1) (by rw [extChartAt_prod]; exact ⟨hp.2,hp.1⟩)
  have hs : ContDiff ℝ ∞ (Prod.swap : E' × E → E × E') := contDiff_snd.prodMk contDiff_fst
  have hm := R.mem
  rw [extChartAt_prod] at hm
  refine ⟨F ∘ Prod.swap,Prod.swap ⁻¹' D,R.isOpen.preimage hs.continuous,?_,
    R.smooth.comp hs.contDiffOn (mapsTo_preimage _ _),fun z hz hD => ?_⟩
  · rw [extChartAt_prod]
    exact hm
  · have h := R.agrees (z.2,z.1)
    rw [extChartAt_prod] at h hz hD ⊢
    exact h ⟨hz.2,hz.1⟩ hD

variable {g : BilinearField I M} {J K : Time.Domain} {t f : M → ℝ} (c : Change J K)

/-- The spatial gradient is the same for both signs of the clock. -/
theorem changed_gradient (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (p : M) :
    Coarea.sliceGradient I g (c.clock t) f p = Coarea.sliceGradient I g t f p := by
  rw [Coarea.sliceGradient,c.normal_eq ht,Coarea.sliceGradient,map_smul,smul_smul,smul_eq_mul]
  rcases c.sign with hs | hs <;> rw [hs]
  · rw [one_mul,mul_one]
  · rw [neg_one_mul,neg_mul_neg,mul_one]

theorem changed_slope (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (p : M) :
    Coarea.slope I g (c.clock t) f p = Coarea.slope I g t f p := by
  rw [Coarea.slope,changed_gradient c ht,Coarea.slope]

end Fields

end Curvature.LowReference.Export
