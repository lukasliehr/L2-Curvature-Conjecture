import Curvature.Cartan.Represented.Coarea.Geometry
import Curvature.Cartan.Represented.Coarea.Volume

/-!
# The Borel face measure with zero endpoint mass

For st:cartan-wave:represented, apply null disintegration only on the
strict cut. Push the induced measure to the full phase level by the
literal inclusion. No regularity of phase values at an endpoint is used.
-/

open Filter Module Set MeasureTheory IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

namespace PhaseFamily
open CutCoarea Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M] {ν : Measure Γ} {C₀ : ℝ}
    (P : PhaseFamily h C₀ ν) (γ : Γ) (w : Angular.Sphere)


def faceSet (v : ℝ) : Set M := {p | t p ∈ P.cut γ ∧ P.u γ w p = v}

theorem face_measurable [BorelSpace M] (v : ℝ) : MeasurableSet (P.faceSet γ w v) := by
  have H := P.measurable_u.comp ((show Measurable (fun _ : M => (γ,w)) from measurable_const).prodMk measurable_id)
  have he : P.faceSet γ w v = (t ⁻¹' P.cut γ) ∩
      ((t ⁻¹' P.cut γ).indicator (P.u γ w)) ⁻¹' {v} := by
    ext x
    by_cases h : t x ∈ P.cut γ
    · simp [faceSet,h]
    · simp [faceSet,h]
  rw [he]
  exact ((P.cut_ord γ).measurableSet.preimage h.slab.clock.continuous.measurable).inter
    (H (measurableSet_singleton v))

abbrev openFace (v : ℝ) := Sheet (P.u γ w ∘ (Subtype.val : P.region γ → M)) v

def includeFace (v : ℝ) (x : P.openFace γ w v) : P.faceSet γ w v :=
  ⟨x.val.val,interior_subset x.val.property,x.property⟩

variable [BorelSpace M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
theorem includeFace_measurable (v : ℝ) : MeasurableEmbedding (P.includeFace γ w v) := by
  have H : MeasurableEmbedding ((Subtype.val : P.faceSet γ w v → M) ∘ P.includeFace γ w v) := by
    have hc : Continuous (P.u γ w ∘ (Subtype.val : P.region γ → M)) :=
      continuousOn_iff_continuous_restrict.mp (P.smooth γ w).continuousOn
    exact (MeasurableEmbedding.subtype_coe (P.region γ).isOpen.measurableSet).comp
      (MeasurableEmbedding.subtype_coe
        (isClosed_eq hc (continuous_const (y := v))).measurableSet)
  refine ⟨Function.Injective.of_comp H.injective,H.measurable.subtype_mk,?_⟩
  intro A hA
  have he := H.measurableSet_image' hA
  rw [Set.image_comp] at he
  exact (MeasurableEmbedding.subtype_coe (P.face_measurable γ w v)).measurableSet_image.mp he

attribute [local instance] leafCountable

open Classical in
def faceMeasure (v : ℝ) : Measure (P.faceSet γ w v) :=
  if hi : (interior (P.cut γ)).Nonempty then
    ((P.faceSetting γ w hi).nuL v).map (P.includeFace γ w v)
  else 0

theorem face_empty (hn : ¬ (interior (P.cut γ)).Nonempty) (v : ℝ) :
    P.faceMeasure γ w v = 0 := by rw [faceMeasure,dif_neg hn]

theorem face_apply (hi : (interior (P.cut γ)).Nonempty) (v : ℝ)
    (F : P.faceSet γ w v → ℝ≥0∞) :
    (∫⁻ q, F q ∂P.faceMeasure γ w v) =
      ∫⁻ q, F (P.includeFace γ w v q) ∂(P.faceSetting γ w hi).nuL v := by
  rw [faceMeasure,dif_pos hi]
  exact (P.includeFace_measurable γ w v).lintegral_map F

theorem face_ends (v : ℝ) :
    P.faceMeasure γ w v {q | t q.val ∉ interior (P.cut γ)} = 0 := by
  by_cases hi : (interior (P.cut γ)).Nonempty
  · have hs : MeasurableSet {q : P.faceSet γ w v | t q.val ∉ interior (P.cut γ)} :=
      (isOpen_interior.preimage (h.slab.clock.continuous.comp continuous_subtype_val)).isClosed_compl.measurableSet
    rw [faceMeasure,dif_pos hi,Measure.map_apply (P.includeFace_measurable γ w v).measurable hs]
    have he : P.includeFace γ w v ⁻¹' {q | t q.val ∉ interior (P.cut γ)} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hq q.val.property
    rw [he,measure_empty]
  · rw [P.face_empty γ w hi]
    rfl

theorem face_area (hi : (interior (P.cut γ)).Nonempty) (v : ℝ)
    {F : P.faceSet γ w v → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂P.faceMeasure γ w v) =
      ∫⁻ r in interior (P.cut γ), ∫⁻ q,
        F (P.includeFace γ w v q) * ENNReal.ofReal (lapse I g t q.val.val)
          ∂(P.faceSetting γ w hi).sheetSection v r := by
  rw [P.face_apply _ _ hi]
  refine ((P.faceSetting γ w hi).lintegral_nuL_time v
    (hF.comp (P.includeFace_measurable γ w v).measurable)).trans ?_
  exact lintegral_congr fun _ => lintegral_congr fun q => congrArg
    (fun n => F (P.includeFace γ w v q) * ENNReal.ofReal n) (P.lapse_eq γ q.val)

end PhaseFamily
end Curvature.Cartan
