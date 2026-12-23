import Curvature.Atoms.FaceMeasure.Leaf
import Curvature.Atoms.Setting.Family
import Curvature.Optical.ShortNull.Faces.Measure
import Curvature.Optical.ShortNull.Traces.Fixed

/-!
# The slice traces of a null face

A null face with the image of a level set of a fixed signed optical phase meets every time slice in
a level surface of the phase on the slice. Its section areas and the closed half norm of the birth
section agree with those of the surface chart in the slice. The trace estimates on the slices give
the predicates (H4) and (H5) of `st:bobo6:setting` with the numerical constant of the trace theorem.
This is a part of `st:fd149-2:predicates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.Face

open Harmonic (X)
open Temporal (Leaf inclusion)
open Angular (Sphere planeAt)
open Optical (FixedPhase)
open Optical.FixedPhase (traceConstant)
open CoordinateDensity (differentialLength covectorSq)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "𝓟" => 𝓘(ℝ,Bel.Boundary.Plane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    {N : Type*} [TopologicalSpace N] [ChartedSpace X N] {Φ : ℝ × N → M}
    {σ : ℝ} {u : M × Sphere → ℝ} {K : ℝ}
    (h : FixedPhase (V := X) A g J t (Leaf J t) (inclusion J t) o Φ σ u a b K)
    (H : Face g J t b) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {v : ℝ}
    (hr : range H.j = {p | t p ∈ Icc H.birth.val b ∧ u (p,θ) = v})

include h in
/-- The sections of a face are embedded surfaces in the leaves. -/
theorem leaf_facts (s : J) :
    letI := (H.face.charts s.val).charted
    ContMDiff 𝓟 S ∞ (H.leafMap s) ∧ Topology.IsEmbedding (H.leafMap s) ∧
      (∀ q, Function.Injective (mfderiv 𝓟 S (H.leafMap s) q)) ∧
      inducedField 𝓟 S (H.leafMap s) (inducedField S A (inclusion J t s) g) =
        inducedField 𝓟 A (H.j ∘ (Subtype.val : Section (t ∘ H.j) s.val → H.carrier)) g := by
  letI := (H.face.charts s.val).charted
  obtain ⟨k,hk,he,hs,hi,-,hm⟩ := H.face.in_leaf (h.slab.smooth s) (h.slab.embedding s)
    (h.slab.immersion s) (h.slab.levels s)
  have hkl : k = H.leafMap s := funext fun q => (h.slab.embedding s).injective (congrFun hk q)
  subst hkl
  exact ⟨hs,he,hi,hm⟩

include hr in
omit [IsManifold (𝓡∂ 4) ∞ M] [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
theorem leaf_level (s : J) (hs : s.val ∈ Icc H.birth.val b) :
    range (H.leafMap s) = (fun z => u (inclusion J t s z,θ)) ⁻¹' {v} := by
  rw [H.leaf_range,hr]
  ext p
  constructor
  · exact fun hp => hp.2
  · exact fun hp => ⟨by rw [show t (inclusion J t s p) = s.val from p.property]; exact hs,hp⟩

include hr in
/-- The trace on the birth section is the half norm in the leaf chart. -/
theorem trace_leaf (f : Leaf J t H.birth → ℝ) (r : ℝ) : H.trace f r ↔
    0 ≤ r ∧ ((h.leafChart H.birth θ e).chart v).half f = ENNReal.ofReal r := by
  letI := (H.face.charts H.birth.val).charted
  letI := (H.face.charts H.birth.val).manifold
  letI : SecondCountableTopology (Section (t ∘ H.j) H.birth.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.leaf_facts h H.birth
  have hg : IsRiemannian 𝓟 (inducedField 𝓟 S (H.leafMap H.birth)
      (inducedField S A (inclusion J t H.birth) g)) := h₄ ▸ H.face.section_metric H.birth.val
  have key := ((h.leafChart H.birth θ e).chart v).trace_half h₁ h₂
    (H.leaf_level θ hr H.birth (left_mem_Icc.mpr H.before.le)) h₃ hg (f := f ∘ H.leafMap H.birth)
    (F := f) (fun _ => rfl) (r := r)
  rw [← key]
  unfold trace
  have gen : ∀ {G G' : BilinearField 𝓟 (Section (t ∘ H.j) H.birth.val)}
      (hG : IsRiemannian 𝓟 G) (hG' : IsRiemannian 𝓟 G'), G = G' →
      (Scalar.Trace hG (f ∘ H.leafMap H.birth) r ↔
        Scalar.Trace hG' (f ∘ H.leafMap H.birth) r) := by
    intro G G' hG hG' he
    subst he
    rfl
  exact gen _ _ h₄.symm

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

include hr in
omit [SecondCountableTopology M] in
/-- The area of a section in the leaf chart. -/
theorem area_leaf (s : J) (hs : s.val ∈ Icc H.birth.val b) :
    (H.face.area s.val).map (H.leafMap s) = ((h.leafChart s θ e).chart v).area := by
  letI := (H.face.charts s.val).charted
  letI := (H.face.charts s.val).manifold
  letI : SecondCountableTopology (Section (t ∘ H.j) s.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.leaf_facts h s
  have hg : IsRiemannian 𝓟 (inducedField 𝓟 S (H.leafMap s)
      (inducedField S A (inclusion J t s) g)) := h₄ ▸ H.face.section_metric s.val
  rw [((h.leafChart s θ e).chart v).area_realization h₁ h₂ (H.leaf_level θ hr s hs) h₃
    hg.toSmoothMetric (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have gen : ∀ {G G' : BilinearField 𝓟 (Section (t ∘ H.j) s.val)} (hG : SmoothMetric 𝓟 G)
      (hG' : SmoothMetric 𝓟 G'), G = G' →
      hG.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) =
        hG'.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) := by
    intro G G' hG hG' he
    subst he
    rfl
  exact congrArg (Measure.map (H.leafMap s))
    (gen (H.face.section_metric s.val).toSmoothMetric hg.toSmoothMetric h₄.symm)

include hr in
omit [SecondCountableTopology M] in
theorem norm_leaf (s : J) (hs : s.val ∈ Icc H.birth.val b) {G : Type*} [NormedAddCommGroup G]
    (f : Leaf J t s → G) (p : ℝ≥0∞) : eLpNorm (f ∘ H.leafMap s) p (H.face.area s.val) =
      eLpNorm f p ((h.leafChart s θ e).chart v).area := by
  have hm : MeasurableSet (range (H.leafMap s)) := by
    rw [H.leaf_level θ hr s hs]
    exact ((Coarea.scalar_contMDiff (h.phase.smooth.fixed θ)).continuous.comp
      (h.slab.smooth s).continuous).measurable
      (measurableSet_singleton v)
  rw [← H.area_leaf h θ e hr s hs]
  exact (((H.leaf_facts h s).2.1.measurableEmbedding hm).eLpNorm_map_measure).symm

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
include h in
/-- The gradient length in (H4) and (H5) is the length of the differential. -/
theorem gradientLength_eq (s : J) (f : Leaf J t s → ℝ) :
    gradientLength (g := g) s f = differentialLength (inducedField S A (inclusion J t s) g) f := by
  funext p
  have hg := h.slab.slice_metric s
  rw [CoordinateDensity.differentialLength_real]
  refine congrArg Real.sqrt ?_
  exact hg.toSmoothMetric.gradient_pairing f p (gradient S (inducedField S A _ g) f p)

end Curvature.Atoms.Face
