import Curvature.Optical.SignedFaces.Predicates.Phases
import Curvature.Optical.SignedFaces.Predicates.Restricted

/-!
# The trace predicates of the signed charts

`st:fd149-2:predicates`. There is one number `C_tr ≥ 1` such that for all signed faces with a real
bound `M` of `‖DL‖_{L³(H)} + ‖DV‖_{L³(H)}` on every full face, and all `0 ≤ r < s ≤ S`, the family
of all restricted faces over `[r,s]` with birth `r` satisfies (H1)–(H5) with the constant
`max(2,M,C_tr)`, where `C_tr` suffices in (H2). The two phases on `[0,s]` with the counting measure
on the signs and the birth `r` satisfy (P1)–(P4) with the same constant.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

namespace Atoms.Face

open Harmonic (X)
open Temporal (Leaf)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField (𝓡∂ 4) M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation (𝓡∂ 4) g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {F : FramedSlab g J t a b o} {H : Face g J t b} {C C' : ℝ}

theorem H3.mono (h : H.H3 F C) (hC : C ≤ C') : H.H3 F C' := fun p hp _ _ _ _ u hu =>
  (h p hp u hu).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

theorem H4.mono (h : H.H4 F C) (hC : C ≤ C') : H.H4 F C' := fun f hf hc => by
  obtain ⟨r,h₁,h₂⟩ := h f hf hc
  exact ⟨r,h₁,h₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)⟩

theorem H5.mono (h : H.H5 F C) (hC : C ≤ C') : H.H5 F C' := fun s hs f hf h₁ h₂ =>
  (h s hs f hf h₁ h₂).trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _) _)

end Atoms.Face

namespace Optical.SignedFaces

open Angular (Space Sphere planeAt)
open FixedPhase (traceConstant)
open Harmonic (X)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Section.Critical (gradientConstant_two halfConstant_planar planarConstant)
open Strategy (Sign)
open Temporal (Leaf inclusion)
open TimeCut (Cut)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] ReferenceCut.leafCharts ReferenceCut.leafManifold

local notation "A" => NormalizedPhase.Interval.model

/-- The numerical constant of the traces. It is chosen before all optical data. -/
def predicateConstant : ℝ := max 1 (traceConstant 2 planarConstant 2)

variable {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D)

section Conditions

variable {r s : ℝ} (hrs : r < s) (hK : (Time.Domain.closedInterval hrs).carrier ⊆ D.times.carrier)

/-- The conditions (H1)–(H5) with the constant `C` for every face `{σu_σ(·,θ) = v}` over `[r,s]`
with birth `r`, and (H2) with the constant `C₂`. -/
def RestrictedConditions (C C₂ : ℝ) : Prop :=
  let K := Time.Domain.closedInterval hrs
  let B := D.cutting hrs hK
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let F := D.framed_slab hrs hK
  ∀ (σ : Sign) (θ : Sphere) (v : ℝ), let H := W.restrictedFace σ θ v hrs hK
    H.face.WeakRegular C ∧ Atoms.Face.H3 F H C ∧ Atoms.Face.H4 H F C ∧ Atoms.Face.H5 H F C ∧
      ∀ f : H.carrier → ℝ, SmoothScalar (𝓡∂ 3) f → ∀ a : ℝ, H.face.initialTrace f a →
        eLpNorm f 6 H.face.faceMeasure ≤ ENNReal.ofReal C₂ *
          (eLpNorm (H.face.sectionGradient f) 2 H.face.faceMeasure +
            eLpNorm (H.face.Lf f) 2 H.face.faceMeasure + eLpNorm f 2 H.face.faceMeasure +
              ENNReal.ofReal a)

/-- A bound of the derivative norms on the full faces holds on the restricted faces. -/
theorem restricted_derivatives {E : ℝ≥0∞} {σ : Sign} {θ : Sphere} {v : ℝ}
    (hd : eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 (W.faceMeasure σ θ v) +
      eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 (W.faceMeasure σ θ v) ≤ E) :
    let K := Time.Domain.closedInterval hrs
    let B := D.cutting hrs hK
    letI := B.charts
    letI := B.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let H := W.restrictedFace σ θ v hrs hK
    eLpNorm (H.face.derivativeLength H.face.L) 3 H.face.faceMeasure +
      eLpNorm (H.face.derivativeLength H.face.Nfield) 3 H.face.faceMeasure ≤ E := by
  intro K B
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro H
  let F := D.framed_slab hrs hK
  have hg (q : H.carrier) : H.face.L q = (W.restricted_phase σ hrs hK).ell (H.j q) θ :=
    ((W.restricted_signed σ θ hrs hK).fullFace_generator B.atlas hrs rfl (σ.val*v) q).trans
      ((W.restricted_phase σ hrs hK).fixed_fields F.slab.slab F.slab.clock θ (H.j q)).2.2
  exact W.face_derivatives hrs hK hd H hg (W.restrictedFace_range σ θ v hrs hK)
    ((W.restrictedFace_measure σ θ v hrs hK).trans_le Measure.restrict_le_self)

/-- The restricted faces satisfy (H1)–(H5) with the larger of the derivative bound and the numerical
trace constant. -/
theorem restricted_conditions {C : ℝ} (hC : predicateConstant ≤ C)
    (hd : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
      eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 (W.faceMeasure σ θ v) +
        eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 (W.faceMeasure σ θ v) ≤ ENNReal.ofReal C) :
    W.RestrictedConditions hrs hK C predicateConstant := by
  let K := Time.Domain.closedInterval hrs
  let B := D.cutting hrs hK
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let F := D.framed_slab hrs hK
  intro σ θ v
  let H := W.restrictedFace σ θ v hrs hK
  obtain ⟨e⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :=
    ⟨(stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))⟩
  have h := W.restricted_fixed σ hrs hK
  have hr := W.restrictedFace_range σ θ v hrs hK
  have h₁ : (1:ℝ) ≤ predicateConstant := le_max_left _ _
  have h₂ : traceConstant 2 planarConstant 2 ≤ predicateConstant := le_max_right _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Atoms.Face.weak_condition h H θ e hr 2 planarConstant (h₁.trans hC) (h₂.trans hC)
      (W.restricted_derivatives hrs hK (hd σ θ v))
  · exact (H.array_condition F h θ e hr gradientConstant_two halfConstant_planar).mono
      (h₂.trans hC)
  · exact (H.half_condition F h θ e hr 2 planarConstant).mono (h₂.trans hC)
  · exact (H.four_condition F h θ e hr 2 planarConstant).mono (h₂.trans hC)
  · intro f hf a ha
    exact (Atoms.Face.sobolev_condition h H θ e hr 2 planarConstant hf ha).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _)

end Conditions

section Prefix

variable {r s : ℝ} (hs : 0 < s) (hK : (Time.Domain.closedInterval hs).carrier ⊆ D.times.carrier)

/-- The restriction to `[0,s]` as a slab for signed families. -/
def prefixSlab :
    let K := Time.Domain.closedInterval hs
    let C := D.cutting hs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    Strategy.PhaseSlab (C.metric D.field) (TimeCut.restricted (cutClock D.times) K) hs :=
  let K := Time.Domain.closedInterval hs
  let C := D.cutting hs hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  .ofFramed (D.framed_slab hs hK)

/-- The two phases on `[0,s]` with the counting measure on the signs and the birth `r`. -/
def prefixPair (hr : r ∈ Icc 0 s) :
    let K := Time.Domain.closedInterval hs
    let C := D.cutting hs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    Strategy.SignedFamily (prefixSlab (D := D) hs hK) (Measure.count : Measure Sign) :=
  let K := Time.Domain.closedInterval hs
  let C := D.cutting hs hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  Strategy.PhaseSlab.pair (prefixSlab hs hK) (fun σ => W.restricted_phase σ hs hK) hr

/-- (P1)–(P4) for the two phases on `[0,s]` with the birth `r < s`. -/
theorem prefix_bounds (hr : r ∈ Ico 0 s) {C : ℝ} (h₂ : 2 ≤ C) (hC : predicateConstant ≤ C)
    (hd : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
      eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 (W.faceMeasure σ θ v) +
        eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 (W.faceMeasure σ θ v) ≤ ENNReal.ofReal C) :
    let K := Time.Domain.closedInterval hs
    let B := D.cutting hs hK
    letI := B.charts
    letI := B.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    (W.prefixPair hs hK ⟨hr.1,hr.2.le⟩).Bounds C := by
  intro K B
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let P := prefixSlab (D := D) hs hK
  have h₁ : (1:ℝ) ≤ predicateConstant := le_max_left _ _
  have h₃ : traceConstant 2 planarConstant 2 ≤ predicateConstant := le_max_right _ _
  refine P.pair_bounds (fun σ => W.restricted_fixed σ hs hK) hr gradientConstant_two
    halfConstant_planar (h₁.trans hC) h₂ (h₃.trans hC) fun σ θ v => ?_
  intro H
  have hv : σ.val * (σ.val * v) = v := by rw [← mul_assoc,sign_square,one_mul]
  have hh := P.pair_range (fun σ => W.restricted_phase σ hs hK) hr σ θ v
  have hf : H.face.faceMeasure.map H.j =
      (P.pair (fun σ => W.restricted_phase σ hs hK) ⟨hr.1,hr.2.le⟩).faceMeasure σ θ v :=
    Strategy.SignedFamily.face_measure _ θ hr.2 v
  refine W.face_derivatives hs hK (v := σ.val*v) (hd σ θ (σ.val*v)) H
    (fun q => Strategy.SignedFamily.face_generator _ θ hr.2 v q) ?_ ?_
  · rw [hv]
    exact hh
  · have hj : Measurable H.j := H.face.smooth.continuous.measurable
    refine (Measure.map_map measurable_subtype_coe hj).symm.trans_le ?_
    rw [hf,P.pair_face (fun σ => W.restricted_phase σ hs hK) ⟨hr.1,hr.2.le⟩ σ θ hr.2 v]
    refine (Measure.map_mono Measure.restrict_le_self measurable_subtype_coe).trans ?_
    exact (W.restricted_measures σ θ hs hK v).2.trans_le Measure.restrict_le_self

end Prefix

/-- **Lemma** `st:fd149-2:predicates`. One number serves all signed faces, all full-face bounds `M`
and all restrictions. -/
theorem trace_predicates : ∃ Ctr : ℝ, 1 ≤ Ctr ∧
    ∀ {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D) {M : ℝ}, 0 ≤ M →
      (∀ (σ : Sign) (θ : Sphere) (v : ℝ),
        eLpNorm (W.derivativeSize σ θ (W.L σ θ)) 3 (W.faceMeasure σ θ v) +
          eLpNorm (W.derivativeSize σ θ (W.V σ θ)) 3 (W.faceMeasure σ θ v) ≤ ENNReal.ofReal M) →
      ∀ {r s : ℝ} (h₀ : 0 ≤ r) (hrs : r < s) (hs : s ≤ S),
        W.RestrictedConditions hrs (Icc_subset_Icc h₀ hs) (max 2 (max M Ctr)) Ctr ∧
        let K := Time.Domain.closedInterval (h₀.trans_lt hrs)
        let hK : K.carrier ⊆ D.times.carrier := Icc_subset_Icc le_rfl hs
        let B := D.cutting (h₀.trans_lt hrs) hK
        letI := B.charts
        letI := B.manifold
        letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
        letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
        (W.prefixPair (h₀.trans_lt hrs) hK ⟨h₀,hrs.le⟩).Bounds (max 2 (max M Ctr)) := by
  refine ⟨predicateConstant,le_max_left _ _,fun W M _ hM r s h₀ hrs hs => ?_⟩
  have h₁ : predicateConstant ≤ max 2 (max M predicateConstant) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : M ≤ max 2 (max M predicateConstant) := (le_max_left _ _).trans (le_max_right _ _)
  have hd := fun σ θ v => (hM σ θ v).trans (ENNReal.ofReal_le_ofReal h₂)
  exact ⟨W.restricted_conditions hrs _ h₁ hd,
    W.prefix_bounds _ _ ⟨h₀,hrs⟩ (le_max_left _ _) h₁ hd⟩
end Optical.SignedFaces
end Curvature
