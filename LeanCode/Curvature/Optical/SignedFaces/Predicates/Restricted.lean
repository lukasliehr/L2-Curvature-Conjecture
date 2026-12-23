import Curvature.Optical.SignedFaces.Hessian
import Curvature.Optical.SignedFaces.Predicates.Derivative
import Curvature.Optical.SignedFaces.Predicates.Face
import Curvature.Optical.SignedFaces.Predicates.Leaves

/-!
# The restricted faces of the signed charts

`st:fd149-2:predicates`. On a closed restriction `[r,s] × ℝ³` with positive length the signed phase
`u_σ` is a fixed phase for the full leaves of the clock. The face `{σu_σ(·,θ) = v}` over the whole
interval is a face with birth `r`. Its generator is `L`, its measure is the restriction of
`n dt dA_t`, and the lengths `|DL|` and `|D(L-T)|` of the face are the observer lengths of the
derivatives in the directions `L`, `E_1`, `E_2`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere)
open Harmonic (X)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)
open Temporal (Leaf inclusion)
open TimeCut (Cut)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] ReferenceCut.leafCharts ReferenceCut.leafManifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D) (σ : Sign) (θ : Sphere) (v : ℝ)
    {r s : ℝ} (hrs : r < s) (hK : (Time.Domain.closedInterval hrs).carrier ⊆ D.times.carrier)

/-- The signed phase on the full leaves of a closed restriction. -/
theorem restricted_fixed :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    FixedPhase (V := X) (𝓡∂ 4) (C.metric D.field) K (TimeCut.restricted (cutClock D.times) K)
      (Leaf K (TimeCut.restricted (cutClock D.times) K))
      (inclusion K (TimeCut.restricted (cutClock D.times) K))
      (C.temporalSpace D.space hK).slab.orientation ((W.fixed σ).restrictMap hrs hK) σ.val
      (fun w => W.u σ (w.1.val,w.2)) r s 2 := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let F := D.framed_slab hrs hK
  have hF : Dispersive.TimeSlab (V := X) (𝓡∂ 4) (C.metric D.field) K
      (TimeCut.restricted (cutClock D.times) K)
      (Leaf K (TimeCut.restricted (cutClock D.times) K))
      (inclusion K (TimeCut.restricted (cutClock D.times) K))
      (C.temporalSpace D.space hK).slab.orientation :=
    { toTemporalSlab := F.slab.slab
      atlas := F.slab.atlas
      smooth_clock := F.slab.clock
      onto := F.slab.onto
      past := F.slab.past }
  exact ((W.fixed σ).restrict hrs hK C).releaf hF

/-- The signed phase at one angle on a closed restriction. -/
theorem restricted_signed :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    Coarea.SignedPhase (V := X) (𝓡∂ 4) (C.metric D.field) K
      (TimeCut.restricted (cutClock D.times) K)
      (Leaf K (TimeCut.restricted (cutClock D.times) K))
      (inclusion K (TimeCut.restricted (cutClock D.times) K)) σ.val
      (fun p => W.u σ (p.val,θ)) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  exact (W.restricted_phase σ hrs hK).fixed (D.framed_slab hrs hK).slab.slab
    (D.framed_slab hrs hK).slab.clock θ

/-- The face `{σu_σ(·,θ) = v}` over `[r,s]`, with birth `r`. -/
def restrictedFace :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    Atoms.Face (C.metric D.field) K (TimeCut.restricted (cutClock D.times) K) s :=
  let K := Time.Domain.closedInterval hrs
  let C := D.cutting hrs hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  (W.restricted_signed σ θ hrs hK).fullFace C.atlas hrs rfl (σ.val*v)

/-- The face is the full level over the closed interval. -/
theorem restrictedFace_range :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    range (W.restrictedFace σ θ v hrs hK).j =
      {p | TimeCut.restricted (cutClock D.times) K p ∈ Icc r s ∧ W.u σ (p.val,θ) = σ.val*v} := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  exact (W.restricted_signed σ θ hrs hK).fullFace_range C.atlas hrs rfl (σ.val*v)

/-- The face measure is the restriction of the intrinsic measure of the full face. -/
theorem restrictedFace_measure :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let H := W.restrictedFace σ θ v hrs hK
    H.face.faceMeasure.map (fun q => (H.j q).val) =
      (W.faceMeasure σ θ v).restrict (window D r s) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro H
  have h₁ := (W.restricted_signed σ θ hrs hK).fullFace_measure C.atlas hrs rfl (σ.val*v)
  have h₂ := (W.restricted_measures σ θ hrs hK (σ.val*v)).2
  rw [← mul_assoc,sign_square,one_mul] at h₂
  rw [← h₂]
  have hj : Measurable H.j := H.face.smooth.continuous.measurable
  exact (Measure.map_map measurable_subtype_coe hj).symm.trans (congrArg (Measure.map _) h₁)

/-- The generator of the restricted phase is the restriction of `L`. -/
theorem restricted_generator (p : Cut (cutClock D.times) (Time.Domain.closedInterval hrs)) :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    mfderiv (𝓡∂ 4) A Subtype.val p ((W.restricted_phase σ hrs hK).ell p θ) = W.L σ θ p.val := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  have h₂ : mfderiv (𝓡∂ 4) A Subtype.val p ((W.restricted_phase σ hrs hK).N p θ) =
      (W.phase σ).N p.val θ := (W.fixed σ).restrict_N hrs hK C p θ
  have h₃ := C.normal D.space.slab.metric D.space.slab.clock p
  rw [Strichartz.Phase.ell,map_add,map_smul,h₂]
  refine (congrArg (· + σ.val • (W.phase σ).N p.val θ) h₃).trans ?_
  exact W.U_L σ p.val θ

section Faces

variable {σ θ v}

/-- On a face of a restriction with the generator of the phase the derivative lengths are the
observer lengths of the ambient derivatives in the directions `L`, `E_1`, `E_2`. -/
theorem face_length {Y : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y) :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    ∀ H : Atoms.Face (C.metric D.field) K (TimeCut.restricted (cutClock D.times) K) s,
      (∀ q, H.face.L q = (W.restricted_phase σ hrs hK).ell (H.j q) θ) →
      (∀ q, W.u σ ((H.j q).val,θ) = σ.val*v) →
    ∀ Z : ∀ p : Cut (cutClock D.times) K, TangentSpace (𝓡∂ 4) p,
      (∀ p, mfderiv (𝓡∂ 4) A Subtype.val p (Z p) = Y p.val) → ∀ q : H.carrier,
        H.face.derivativeLength (fun q => Z (H.j q)) q = W.derivativeSize σ θ Y (H.j q).val := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro H hg hv Z hZ q
  have e := C.etale D.space.slab.dimension
  obtain ⟨f,h₁,h₂,h₃⟩ := H.face.derivativeLength_etale e D.setting.metric D.setting.clock hY hZ q
  have hj : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 4) H.j q := H.face.smooth.mdifferentiable (by simp) q
  have hf : W.Frame σ θ (H.j q).val f := by
    refine ⟨h₁,fun i => (h₂ i).1,fun i => ?_⟩
    obtain ⟨w,hw⟩ := (h₂ i).2
    have hl (y : H.carrier) : W.U σ ((H.j y).val,θ) = v := by
      change σ.val * W.u σ ((H.j y).val,θ) = v
      rw [hv y,← mul_assoc,sign_square,one_mul]
    have hk := mfderiv_comp_apply q (g := Subtype.val) (f := H.j) (e.mdiff (H.j q)) hj w
    rw [← hw]
    refine (congrArg (mvfderiv A (fun p => W.U σ (p,θ)) (H.j q).val) hk.symm).trans ?_
    exact level_tangent_in_kernel ((W.U_phase σ).smooth.fixed θ) ((e.mdiff _).comp q hj) hl w
  have hL : mfderiv (𝓡∂ 4) A Subtype.val (H.j q) (H.face.L q) = W.L σ θ (H.j q).val :=
    (congrArg _ (hg q)).trans (W.restricted_generator σ θ hrs hK (H.j q))
  have hs := (W.derivativeSize_frame σ θ Y hf).symm
  have h₄ : H.face.derivativeLength (fun q => Z (H.j q)) q ^ 2 =
      W.derivativeSize σ θ Y (H.j q).val ^ 2 := by
    refine h₃.trans (Eq.trans ?_ hs)
    exact congrArg (fun x => Atoms.NullFace.observerSq D.field (cutClock D.times) (H.j q).val
      (D.nabla Y (H.j q).val x) + ∑ i, D.observer (H.j q).val (D.nabla Y (H.j q).val (f i))) hL
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp h₄

/-- The bound (H1) on a face of a restriction follows from the bound on the full face. -/
theorem face_derivatives {M : ℝ≥0∞}
    (hM : eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 (W.faceMeasure σ θ v) +
      eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 (W.faceMeasure σ θ v) ≤ M) :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    ∀ H : Atoms.Face (C.metric D.field) K (TimeCut.restricted (cutClock D.times) K) s,
      (∀ q, H.face.L q = (W.restricted_phase σ hrs hK).ell (H.j q) θ) →
      range H.j = {p | TimeCut.restricted (cutClock D.times) K p ∈ Icc H.birth.val s ∧
        W.u σ (p.val,θ) = σ.val*v} →
      H.face.faceMeasure.map (fun q => (H.j q).val) ≤ W.faceMeasure σ θ v →
        eLpNorm (H.face.derivativeLength H.face.L) 3 H.face.faceMeasure +
          eLpNorm (H.face.derivativeLength H.face.Nfield) 3 H.face.faceMeasure ≤ M := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro H hg hr hm
  have hv (q : H.carrier) : W.u σ ((H.j q).val,θ) = σ.val*v := by
    have hq : H.j q ∈ range H.j := mem_range_self q
    rw [hr] at hq
    exact hq.2
  let U := W.restricted_phase σ hrs hK
  let Z (p : Cut (cutClock D.times) K) : TangentSpace (𝓡∂ 4) p := U.ell p θ
  let Z' (p : Cut (cutClock D.times) K) : TangentSpace (𝓡∂ 4) p :=
    Z p - normal (𝓡∂ 4) (C.metric D.field) (TimeCut.restricted (cutClock D.times) K) p
  have hZ (p : Cut (cutClock D.times) K) :
      mfderiv (𝓡∂ 4) A Subtype.val p (Z p) = W.L σ θ p.val :=
    W.restricted_generator σ θ hrs hK p
  have hZ' (p : Cut (cutClock D.times) K) :
      mfderiv (𝓡∂ 4) A Subtype.val p (Z' p) = W.V σ θ p.val := by
    refine (map_sub _ _ _).trans ?_
    rw [hZ]
    refine (congrArg (W.L σ θ p.val - ·)
      (C.normal D.space.slab.metric D.space.slab.clock p)).trans ?_
    exact add_sub_cancel_left _ _
  have h₁ : H.face.derivativeLength H.face.L =
      W.derivativeSize σ θ (W.L σ θ) ∘ fun q => (H.j q).val := by
    have hL : H.face.L = fun q => Z (H.j q) := funext hg
    rw [hL]
    exact funext (W.face_length hrs hK (W.smooth_L σ θ) H hg hv Z hZ)
  have h₂ : H.face.derivativeLength H.face.Nfield =
      W.derivativeSize σ θ (W.V σ θ) ∘ fun q => (H.j q).val := by
    have hN : H.face.Nfield = fun q => Z' (H.j q) := funext fun q =>
      congrArg (· - normal (𝓡∂ 4) (C.metric D.field)
        (TimeCut.restricted (cutClock D.times) K) (H.j q)) (hg q)
    rw [hN]
    exact funext (W.face_length hrs hK (W.smooth_V σ θ) H hg hv Z' hZ')
  have hc : Continuous (TimeCut.restricted (cutClock D.times) K) :=
    (Coarea.scalar_contMDiff D.setting.clock).continuous.comp continuous_subtype_val
  have hu : Continuous fun p : Cut (cutClock D.times) K => W.u σ (p.val,θ) :=
    (Coarea.scalar_contMDiff ((W.phase σ).smooth.fixed θ)).continuous.comp continuous_subtype_val
  have hj : MeasurableEmbedding H.j := by
    refine H.face.embedding.measurableEmbedding ?_
    rw [hr]
    exact (measurableSet_Icc.preimage hc.measurable).inter
      (measurableSet_eq_fun hu.measurable measurable_const)
  have hK' : MeasurableSet (cutClock D.times ⁻¹' K.carrier) :=
    measurableSet_Icc.preimage (Coarea.scalar_contMDiff D.setting.clock).continuous.measurable
  have he : MeasurableEmbedding fun q => (H.j q).val :=
    (MeasurableEmbedding.subtype_coe hK').comp hj
  rw [h₁,h₂,← he.eLpNorm_map_measure,← he.eLpNorm_map_measure]
  exact (add_le_add (eLpNorm_mono_measure _ hm) (eLpNorm_mono_measure _ hm)).trans hM

end Faces

end Curvature.Optical.SignedFaces
