import Curvature.LowReference.ExportGeometry.Statement
import Curvature.ProductSlab.PullbackMeasure

/-!
# The faces of two clocks

For `st:fd180-6:geometry`. A section `{t = r, u = c}` of a slab is a surface in the spacetime, and
its area is determined by the metric and by the set alone. So two null settings over the same metric
have the same section areas on equal sections, also for different clocks and different charts of the
leaves. If the clocks differ by the factor `q = ±1` and the lapses agree, the measures `n dt dA` of
corresponding levels are equal. This gives the full faces of the export.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportGeometry

open Coarea (NullSetting)
open Coarea.NullSetting (Plane)

local notation "D₂" => 𝓘(ℝ,Plane)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {E H M V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t t' u u' : M → ℝ}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {D D' : Time.Domain} {P : D → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {P' : D' → Type*}
    [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace V' (P' r)] {j' : ∀ r, P' r → M}
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)]
    [∀ r, IsManifold 𝓘(ℝ,V') ∞ (P' r)] [∀ r, MeasurableSpace (P' r)] [∀ r, BorelSpace (P' r)]
    [∀ r, SecondCountableTopology (P' r)]
    (n : NullSetting (V := V) I g D t P j u) (n' : NullSetting (V := V') I g D' t' P' j' u')

omit [SecondCountableTopology M] in
/-- Equal sections have equal areas. -/
theorem section_area (r : D) (r' : D') {c c' : ℝ}
    (hs : n.sectionSet r.val c = n'.sectionSet r'.val c') :
    n.sectionMeasure r.val c = n'.sectionMeasure r'.val c' := by
  letI := (n.embedded r c).charted
  letI := (n.embedded r c).manifold
  letI := (n'.embedded r' c').charted
  letI := (n'.embedded r' c').manifold
  have h : range (n.sectionInclusion r c) = range (n'.sectionInclusion r' c') := by
    rw [n.section_range,n'.section_range,hs]
  obtain ⟨e,h₁,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 2) ℝ)
    (n.section_smooth r c) (n'.section_smooth r' c') (n.section_embedding r c)
    (n'.section_embedding r' c') (n.section_injective r c) (n'.section_injective r' c') h
    (n.section_metric r c) (n'.section_metric r' c')
  rw [n.sectionMeasure_eq,n'.sectionMeasure_eq]
  exact (congrArg (fun k => Measure.map k (n.area r c)) h₁.symm).trans
    ((Measure.map_map (n'.section_embedding r' c').continuous.measurable
      e.continuous.measurable).symm.trans
      (congrArg (Measure.map (n'.sectionInclusion r' c')) hm.map_eq))

/-- The change of variables `s ↦ qs` in a time domain. -/
theorem time_change {q : ℝ} (hq : q = 1 ∨ q = -1) (hD : ∀ s, s ∈ D'.carrier ↔ q * s ∈ D.carrier)
    (G : ℝ → ℝ≥0∞) : (∫⁻ s in D'.carrier, G (q * s)) = ∫⁻ r in D.carrier, G r := by
  have hm : MeasurePreserving (fun s : ℝ => q * s) volume volume := by
    rcases hq with rfl | rfl
    · rw [show (fun s : ℝ => 1 * s) = id from funext one_mul]
      exact MeasurePreserving.id volume
    · simpa only [neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : MeasurableEmbedding (fun s : ℝ => q * s) :=
    measurableEmbedding_mulLeft₀ (by rcases hq with rfl | rfl <;> norm_num)
  have hs : D'.carrier = (fun s : ℝ => q * s) ⁻¹' D.carrier := ext hD
  rw [hs]
  exact hm.setLIntegral_comp_preimage_emb he G D.carrier

/-- The measures `n dt dA` of corresponding levels agree for the clocks `t` and `t' = qt`. -/
theorem face_area {q : ℝ} (hq : q = 1 ∨ q = -1) (hD : ∀ s, s ∈ D'.carrier ↔ q * s ∈ D.carrier)
    (hl : ∀ p, lapse I g t' p = lapse I g t p) {c c' : ℝ}
    (hs : ∀ s, n'.sectionSet s c' = n.sectionSet (q * s) c) :
    (n'.nuL c').map Subtype.val = (n.nuL c).map Subtype.val := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_subtype_coe,lintegral_map hf measurable_subtype_coe,
    n'.nuL_ambient c' hf,n.nuL_ambient c hf]
  refine Eq.trans ?_ (time_change hq hD fun r =>
    ∫⁻ p, f p * ENNReal.ofReal (n.n p) ∂n.sectionMeasure r c)
  refine setLIntegral_congr_fun D'.connected.measurableSet fun s hs' => ?_
  refine Eq.trans (congrArg (fun μ => ∫⁻ p, f p * ENNReal.ofReal (n'.n p) ∂μ)
    (section_area n' n ⟨s,hs'⟩ ⟨q * s,(hD s).mp hs'⟩ (hs s))) ?_
  exact lintegral_congr fun p => congrArg (fun x => f p * ENNReal.ofReal x) (hl p)

end Curvature.LowReference.ExportGeometry
