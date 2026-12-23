import Curvature.Aggregation.PhaseTransport.Joint

/-!
# The covariant derivative of a tensor integral

Differentiation part of Lemma `st:aggregation:phase`. In the preferred chart the covariant
derivative of a complex tensor field is the coordinate derivative of its components minus the
connection matrix in every slot. The connection matrix does not depend on the frequency and passes
through the integral. This gives the derivative of a tensor integral at an interior time.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Spectral
open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Optical.Slab (side coord)
open Chart (Lin slotAction slotAction_apply)
open Function (update)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {r : ℕ} {p : ℝ × M}

section Tensor

variable {U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ} {L : ℝ × E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℂ}

omit [FiniteDimensional ℝ E] in
theorem repC_preferred (U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ) (p : ℝ × M) :
    repC (preferred p) U (coords (preferred p) p) = U p := by
  have h1 := repT_preferred (fun q => reT (U q)) p
  have h2 := repT_preferred (fun q => imT (U q)) p
  rw [← split (U p),← split (repC (preferred p) U (coords (preferred p) p))]
  exact congrArg₂ (fun a b => cx a + Complex.I • cx b) h1 h2

omit [FiniteDimensional ℝ E] in
theorem slotSum_add (B : ℝ × E →L[ℝ] ℝ × E) (F G : (ℝ × E) [×r]→L[ℝ] ℂ) :
    slotSum B (F + G) = slotSum B F + slotSum B G := by
  simp only [← slotL_apply,map_add]

omit [FiniteDimensional ℝ E] in
theorem slotSum_smul (B : ℝ × E →L[ℝ] ℝ × E) (c : ℂ) (F : (ℝ × E) [×r]→L[ℝ] ℂ) :
    slotSum B (c • F) = c • slotSum B F := by
  simp only [← slotL_apply,map_smul]

variable (hL : HasFDerivWithinAt (repC (preferred p) U) L (side J.carrier E)
    (coords (preferred p) p)) (hp : p.1 ∈ J.carrier)
include hL hp

/-- The covariant derivative of a complex tensor field in the preferred chart. -/
theorem covC_eq (X : ℝ × E) : covC D p U X =
    L X - slotSum (D.ΓIn (preferred p) (coords (preferred p) p) X) (U p) := by
  have hu := side_point J E (z := coords (preferred (E := E) p) p) hp
  have h1 : fderivWithin ℝ (repT (preferred p) fun q => reT (U q)) (side J.carrier E)
      (coords (preferred p) p) = reT.comp L := by
    have h6 : (repT (preferred p) fun q => reT (U q)) = fun z => reT (repC (preferred p) U z) :=
      rfl
    rw [h6]
    exact (reT.hasFDerivAt.comp_hasFDerivWithinAt _ hL).fderivWithin hu
  have h2 : fderivWithin ℝ (repT (preferred p) fun q => imT (U q)) (side J.carrier E)
      (coords (preferred p) p) = imT.comp L := by
    have h6 : (repT (preferred p) fun q => imT (U q)) = fun z => imT (repC (preferred p) U z) :=
      rfl
    rw [h6]
    exact (imT.hasFDerivAt.comp_hasFDerivWithinAt _ hL).fderivWithin hu
  set Γ := D.ΓIn (preferred p) (coords (preferred p) p) X
  have h3 : D.covT p (fun q => reT (U q)) X =
      reT (L X) - slotAction (E := ℝ × E) r Γ (reT (U p)) := by
    change fderivWithin ℝ (repT (preferred p) fun q => reT (U q)) (side J.carrier E)
      (coords (preferred p) p) X - slotAction (E := ℝ × E) r Γ
        (repT (preferred p) (fun q => reT (U q)) (coords (preferred p) p)) = _
    rw [h1,repT_preferred]
    rfl
  have h4 : D.covT p (fun q => imT (U q)) X =
      imT (L X) - slotAction (E := ℝ × E) r Γ (imT (U p)) := by
    change fderivWithin ℝ (repT (preferred p) fun q => imT (U q)) (side J.carrier E)
      (coords (preferred p) p) X - slotAction (E := ℝ × E) r Γ
        (repT (preferred p) (fun q => imT (U q)) (coords (preferred p) p)) = _
    rw [h2,repT_preferred]
    rfl
  have h5 : slotSum Γ (U p) = cx (slotAction (E := ℝ × E) r Γ (reT (U p))) +
      Complex.I • cx (slotAction (E := ℝ × E) r Γ (imT (U p))) := by
    conv_lhs => rw [← split (U p)]
    rw [slotSum_add,slotSum_smul,slotSum_cx,slotSum_cx]
  rw [covC,h3,h4,map_sub,map_sub,h5]
  conv_rhs => rw [← split (L X)]
  rw [smul_sub]
  abel

end Tensor

variable {P : PositivePhase D ChartPlane (univ : Set Sphere)}
    {T : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℝ} {Q : Set Space} {h : Space → ℂ}
    (d : Datum Q h) (hQ : Support Q) (hT : P.JointTensor T) (hp : p.1 ∈ interior J.carrier)
include d hQ hT hp

/-- At an interior time a tensor integral with a jointly smooth kernel is differentiable, and the
covariant derivative passes through the integral. -/
theorem field_derivative :
    DifferentiableAt ℝ (repC (preferred p) (field P (fun p θ => cx (T p θ)) h))
        (coords (preferred p) p) ∧
      ∀ X, covC D p (field P (fun p θ => cx (T p θ)) h) X =
        synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => cx (D.covT p (fun q => T q θ) X)) h +
          synthesis (fun θ => P.u (p.1,p.2,θ))
            (fun θ => (Complex.I * ((diff J (P.phase θ) p X : ℝ) : ℂ)) • cx (T p θ))
              (radiusMul h) := by
  have hJ : p.1 ∈ J.carrier := interior_subset hp
  have hχ := preferred_atlas (E := E) p
  have hz := point_region (E := E) hJ
  have hx : (coords (preferred (E := E) p) p).2 ∈ (preferred (E := E) p).target := hz.2.2
  have hn : region J (preferred (E := E) p) ∈ 𝓝 (coords (preferred p) p) := region_interior hp hx
  have ha := (tensor_chart hT hχ).clm cx
  obtain ⟨L,h1,h2⟩ := chart_derivative d hQ (phase_chart P hχ) ha hp hx
  have h3 : repC (preferred p) (field P (fun p θ => cx (T p θ)) h) =ᶠ[𝓝 (coords (preferred p) p)]
      fun z => synthesis (fun θ => P.u (z.1,(preferred p).symm z.2,θ))
        (fun θ => cx (repT (preferred p) (fun p => T p θ) z)) h := by
    filter_upwards [hn] with z hz using repC_field d hQ hT hz
  have h4 := h1.congr_of_eventuallyEq h3
  refine ⟨h4.differentiableAt,fun X => ?_⟩
  set Γ := D.ΓIn (preferred p) (coords (preferred p) p) X with hΓ
  have h5 : (fun θ => P.u ((coords (preferred (E := E) p) p).1,
      (preferred (E := E) p).symm (coords (preferred p) p).2,θ)) = fun θ => P.u (p.1,p.2,θ) := by
    funext θ
    exact congrArg (fun x => P.u (p.1,x,θ)) ((preferred (E := E) p).left_inv (preferred_source p))
  have hf := tensor_fibre hT hJ
  have h6 : ∀ θ, fderivWithin ℝ (fun w => cx (repT (preferred p) (fun p => T p θ) w))
      (side J.carrier E) (coords (preferred p) p) X =
        cx (fderivWithin ℝ (repT (preferred p) fun p => T p θ) (side J.carrier E)
          (coords (preferred p) p) X) := fun θ =>
    congrArg (fun L : ℝ × E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℂ => L X)
      (((cx (V := ℝ × E) (r := r)).hasFDerivAt.comp_hasFDerivWithinAt _
        ((tensor_chart hT hχ).has hz θ)).fderivWithin (side_point J E hJ))
  have h7 : ∀ θ, cx (D.covT p (fun q => T q θ) X) =
      cx (fderivWithin ℝ (repT (preferred p) fun p => T p θ) (side J.carrier E)
        (coords (preferred p) p) X) - slotSum Γ (cx (T p θ)) := fun θ => by
    rw [slotSum_cx,← map_sub]
    refine congrArg cx ?_
    change fderivWithin ℝ (repT (preferred p) fun q => T q θ) (side J.carrier E)
      (coords (preferred p) p) X - slotAction (E := ℝ × E) r Γ (repT (preferred p) (fun q => T q θ)
        (coords (preferred p) p)) = _
    rw [repT_preferred]
  have h8 : slotSum Γ (field P (fun p θ => cx (T p θ)) h p) =
      synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => slotSum Γ (cx (T p θ))) h := by
    have h9 : slotL Γ (synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => cx (T p θ)) h) =
        synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => slotL Γ (cx (T p θ))) h :=
      synthesis_map (slotL Γ) (fibre_integrable P d hQ (cx.continuous.comp hf) hJ)
    simp only [slotL_apply] at h9
    exact h9
  have h9 : Continuous fun θ => cx (fderivWithin ℝ (repT (preferred p) fun p => T p θ)
      (side J.carrier E) (coords (preferred p) p) X) :=
    cx.continuous.comp ((ContinuousLinearMap.apply ℝ _ X).continuous.comp
      ((tensor_chart hT hχ).deriv.slice hz))
  have h10 : Continuous fun θ => slotSum Γ (cx (T p θ)) := by
    have h11 : Continuous fun θ => slotL Γ (cx (T p θ)) :=
      (slotL Γ).continuous.comp (cx.continuous.comp hf)
    simpa only [slotL_apply] using h11
  rw [covC_eq h4.hasFDerivWithinAt hJ,h2,h8]
  simp only [h5,h6,h7,repT_preferred]
  rw [synthesis_sub (fibre_integrable P d hQ h9 hJ) (fibre_integrable P d hQ h10 hJ)]
  exact add_sub_right_comm _ _ _

end Curvature.Aggregation.PhaseTransport
