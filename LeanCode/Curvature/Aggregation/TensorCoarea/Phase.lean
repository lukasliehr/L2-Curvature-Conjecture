import Curvature.Aggregation.TensorCoarea.Tensor

/-!
# Smooth slabs and optical slabs

Lemma `st:fm136-5:tensor-coarea`. The hypotheses of the lemma, smooth slice metrics, a smooth lapse
and a smooth function `u` within the slab, give a slab for the coarea formula. The spatial
smoothness at a fixed time, also at the caps, follows by composition with the insertion of the
slice, which takes values in the slab. An optical slab with its positive phase is another instance.
There the measures and the coarea factor are those of Definition `st:fm136-1:optical-slab`.
-/

open Bundle Filter Set Module Manifold IsManifold MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere ChartPlane σ)
open Atlas (coefficients)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (space sectionArea face)

section Smooth

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M]

/-- A slab `K × Σ` from smooth data within the slab. The function `u` has the coarea factor
`b_ω = |∇u_ω|⁻¹ > 0`, that is a nonzero slice differential. -/
def LevelSlab.ofSmooth (hd : finrank ℝ X = 3) (hK : MeasurableSet K) (n : ℝ × M → ℝ)
    (h : ℝ → BilinearField 𝓘(ℝ,X) M) (u : ℝ × M × Sphere → ℝ)
    (hh : ∀ t ∈ K, IsRiemannian 𝓘(ℝ,X) (h t))
    (smooth_n : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,X)) 𝓘(ℝ,ℝ) ∞ n (K ×ˢ univ))
    (smooth_h : ∀ χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M,
      ContDiffOn ℝ ∞ (fun z : ℝ × X => coefficients χ (h z.1) z.2) (K ×ˢ χ.target))
    (smooth_u : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,X).prod 𝓘(ℝ,ChartPlane))) 𝓘(ℝ,ℝ) ∞ u (K ×ˢ univ))
    (hu : ∀ t ∈ K, ∀ x θ, mvfderiv 𝓘(ℝ,X) (fun y => u (t,y,θ)) x ≠ 0) : LevelSlab K X M where
  dimension := hd
  time := hK
  n := n
  h := h
  u := u
  riemannian := hh
  continuous_n := smooth_n.continuousOn
  continuous_h χ hχ := (smooth_h χ hχ).continuousOn
  continuous_u := smooth_u.continuousOn
  smooth_u t ht θ := by
    have h1 : ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,ℝ).prod (𝓘(ℝ,X).prod 𝓘(ℝ,ChartPlane))) ∞
        fun x : M => (t,x,θ) := contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)
    exact smooth_u.comp_contMDiff h1 fun x => ⟨ht,mem_univ _⟩
  regular := hu

end Smooth

section Phase

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere))

/-- An optical slab with its phase. -/
def ofPhase : LevelSlab J.carrier E M where
  dimension := D.dimension
  time := Optical.PhaseSlab.carrier_measurable J
  n := D.n
  h := D.h
  u := P.u
  riemannian := D.riemannian
  continuous_n := Optical.PhaseSlab.smooth_continuousOn D.smooth_lapse
  continuous_h χ hχ z hz :=
    (D.smooth_spatialIn hz hχ).continuousWithinAt.mono fun _ hw => ⟨hw.1,mem_univ _⟩
  continuous_u := by
    have h1 := Optical.PhaseSlab.joint_continuousOn (P := P) Optical.PhaseSlab.joint_u
    have h2 : Continuous fun p : ℝ × M × Sphere => ((p.1,p.2.1),p.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact h1.comp h2.continuousOn fun p hp => ⟨⟨hp.1,mem_univ _⟩,mem_univ _⟩
  smooth_u t ht θ := Optical.PhaseSlab.slice_smooth P (mem_univ θ) ht
  regular t ht x θ := Optical.PhaseSlab.dx_ne_zero P (p := (t,x)) ht (mem_univ θ)

theorem ofPhase_phase (p : ℝ × M) : (ofPhase P).phase p = fun θ => P.u (p.1,p.2,θ) := rfl

variable {t : ℝ} {θ : Sphere}

theorem ofPhase_b (ht : t ∈ J.carrier) (x : M) : (ofPhase P).b (t,x) θ = P.b (t,x) θ :=
  Optical.PhaseSlab.regular_lapse P ht (mem_univ θ) x

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem ofPhase_area (t v : ℝ) (θ : Sphere) : (ofPhase P).area t v θ = sectionArea P t v θ := by
  by_cases ht : t ∈ J.carrier
  · rw [(ofPhase P).area_eq ht,Optical.PhaseSlab.sectionArea_eq P ht (mem_univ θ)]
    rfl
  · rw [Optical.PhaseSlab.sectionArea_outside P fun h => ht h.1]
    exact dif_neg ht

theorem ofPhase_sectionNorm (A : Set Sphere) (N : ℝ × M → Sphere → ℝ≥0∞) (t : ℝ) :
    (ofPhase P).sectionNorm A N t =
      ⨆ v : ℝ, ⨆ θ ∈ A, eLpNorm (fun x => N (t,x) θ) 2 (sectionArea P t v θ) := by
  simp only [LevelSlab.sectionNorm,ofPhase_area]

variable [MeasurableSpace E] [BorelSpace E]

theorem ofPhase_slice (t : ℝ) :
    (ofPhase P).sliceVolume t = Optical.PhaseSlab.sliceVolume D t := rfl

theorem ofPhase_flat : (ofPhase P).flatVolume = Optical.PhaseSlab.flatVolume D := by
  have h1 : (ofPhase P).volumeKernel = Optical.PhaseSlab.sliceKernel D := Kernel.ext fun t => rfl
  rw [LevelSlab.flatVolume,Optical.PhaseSlab.flatVolume,h1]

theorem ofPhase_slab : (ofPhase P).slabVolume = Optical.PhaseSlab.slabVolume D := by
  rw [Optical.PhaseSlab.slabVolume_eq,LevelSlab.slabVolume,ofPhase_flat]
  rfl

/-- The face norm is the `L²` norm for the measure `dt dA_t` on the null hypersurfaces. -/
theorem ofPhase_faceNorm {A : Set Sphere} {N : ℝ × M → Sphere → ℝ≥0∞}
    (hN : LevelSlab.BorelLength J.carrier A N) : (ofPhase P).faceNorm A N =
      ⨆ v : ℝ, ⨆ θ ∈ A, eLpNorm (fun p => N p θ) 2 (face P v θ) := by
  refine iSup_congr fun v => iSup_congr fun θ => iSup_congr fun hθ => ?_
  have h1 : Measurable fun p : ℝ × M => LevelSlab.lengthExt J.carrier A N p θ^2 :=
    (Measurable.comp hN (measurable_id.prodMk measurable_const)).pow_const 2
  have h2 : ∫⁻ t in J.carrier, ∫⁻ x, N (t,x) θ^2 ∂(ofPhase P).area t v θ =
      ∫⁻ p, N p θ^2 ∂face P v θ := by
    have h3 : ∫⁻ p, N p θ^2 ∂face P v θ =
        ∫⁻ p, LevelSlab.lengthExt J.carrier A N p θ^2 ∂face P v θ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Optical.PhaseSlab.face_ae P (mem_univ θ) v] with p hp
      exact congrArg (·^2) (LevelSlab.lengthExt_eq hp.1 hθ p.2).symm
    rw [h3,Optical.PhaseSlab.lintegral_face P h1]
    refine setLIntegral_congr_fun (Optical.PhaseSlab.carrier_measurable J) fun t ht => ?_
    simp only [ofPhase_area,LevelSlab.lengthExt_eq ht hθ]
  rw [h2,← length_square,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

end Phase

end Curvature.Aggregation.TensorCoarea
