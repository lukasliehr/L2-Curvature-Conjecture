import Curvature.Hilbert.Sections.Measurable
import Curvature.Optical.PhaseSlab.Faces
import Curvature.TransportCap.Frame.Ortho

/-!
# Borel frames of the slices

For the spatial tensors of Definition `st:fm139-1:cap-data`. A spatial field is Borel if its
components in every smooth chart are Borel. The slices have a Borel orthonormal frame on the whole
slab. One orthonormalizes the coordinate vectors of countably many charts and takes the first chart
which contains the point.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Observer (OrthoFrame)
open Atlas (differential transition_apply transition_smooth)

variable {J : Time.Domain} {E M Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [MeasurableSpace M] [MeasurableSpace E] [MeasurableSpace Ω]

variable (J) in
/-- A family of slice vectors which is Borel jointly in the point of the slab and a parameter. The
components are taken in every smooth chart. -/
def BorelVector (B : Set Ω) (Y : ℝ × M → Ω → E) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict
    fun z => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.1.2 : E →L[ℝ] E) (Y z.1 z.2))

/-- An orthonormal frame of the slices with Borel components on the slab. -/
structure SliceFrame (D : NormalSlab J E M) where
  basis : ℝ × M → Basis (Fin 3) ℝ E
  ortho : ∀ p : ℝ × M, p.1 ∈ J.carrier → OrthoFrame (D.slice p).toBilinForm (basis p)
  borel : ∀ i, ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, Measurable ((J.carrier ×ˢ χ.source).restrict
    fun p : ℝ × M => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ p.2 : E →L[ℝ] E) (basis p i))

section Existence

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E]
    (D : NormalSlab J E M)

omit [MeasurableSpace M] [MeasurableSpace E] [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M]
  [SecondCountableTopology M] [BorelSpace E] in
/-- The orthonormalized coordinate vectors of a chart. -/
private theorem chart_frame {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (b : Basis (Fin 3) ℝ E) :
    ∃ c : Basis (Fin 3) ℝ E, (∀ i, c i = (differential hχ hx).symm
      (Ortho.triple b (D.spatialIn χ (coords χ p)) i)) ∧
        OrthoFrame (D.slice p).toBilinForm c := by
  have hz : (coords χ p).1 ∈ J.carrier ∧ (coords χ p).2 ∈ χ.target := ⟨hp,χ.map_source hx⟩
  have hs := D.spatialIn_symm hz hχ
  have hq := D.spatialIn_pos hz hχ
  obtain ⟨c,hc⟩ := Ortho.exists_basis b hs hq
  refine ⟨c.map (differential hχ hx).symm.toLinearEquiv,fun i => ?_,fun i j => ?_⟩
  · rw [← hc i]
    rfl
  · rw [← Ortho.triple_ortho b hs hq i j,← hc i,← hc j]
    have h := D.spatialIn_coords hχ hx ((differential hχ hx).symm (c i))
      ((differential hχ hx).symm (c j))
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- On the part where the chart is fixed, the components of the orthonormalized coordinate vectors
in any other chart are Borel. -/
private theorem chart_borel {χ ξ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hξ : ξ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (b : Basis (Fin 3) ℝ E)
    (i : Fin 3) {W : Set ↥(J.carrier ×ˢ ξ.source)} (hW : ∀ q ∈ W, q.val.2 ∈ χ.source) :
    Measurable fun q : W => fderiv ℝ (ξ ∘ χ.symm) (χ q.val.val.2)
      (Ortho.triple b (D.spatialIn χ (coords χ q.val.val)) i) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper_real _
  have h0 : Continuous fun q : W => χ q.val.val.2 := χ.continuousOn.comp_continuous
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      fun q => hW q.val q.property
  have h1 : Continuous fun q : W => fderiv ℝ (ξ ∘ χ.symm) (χ q.val.val.2) :=
    (transition_smooth hχ hξ).continuousOn.comp_continuous h0 fun q =>
      ⟨χ.map_source (hW q.val q.property),by
        rw [mem_preimage,χ.left_inv (hW q.val q.property)]
        exact q.val.property.2⟩
  have h2 : ContinuousOn (D.spatialIn χ) (J.carrier ×ˢ χ.target) := fun z hz =>
    (D.smooth_spatialIn hz hχ).continuousWithinAt.mono fun w hw => ⟨hw.1,mem_univ _⟩
  have h3 : Continuous fun q : W => D.spatialIn χ (coords χ q.val.val) := h2.comp_continuous
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk h0)
      fun q => ⟨q.val.property.1,χ.map_source (hW q.val q.property)⟩
  exact ContinuousLinearMap.measurable_apply₂.comp
    (h1.measurable.prodMk ((Ortho.triple_borel b i).comp h3.measurable))

/-- Every slab has a Borel orthonormal frame. -/
theorem exists_frame : Nonempty (SliceFrame D) := by
  classical
  let b : Basis (Fin 3) ℝ E := finBasisOfFinrankEq ℝ E D.dimension
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨⟨fun _ => b,fun p => (hM.false p.2).elim,fun _ χ _ =>
      haveI : IsEmpty ↥(J.carrier ×ˢ χ.source) := ⟨fun p => hM.false p.val.2⟩
      measurable_of_empty _⟩⟩
  obtain ⟨S,hS,hU⟩ := TopologicalSpace.countable_cover_nhds
    fun x : M => (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  have hcov (x : M) : ∃ y ∈ S, x ∈ (chartAt E y).source := by
    have h : x ∈ ⋃ y ∈ S, (chartAt E y).source := hU.symm ▸ mem_univ x
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp h
    exact ⟨y,hy,hx⟩
  obtain ⟨f,rfl⟩ := hS.exists_eq_range (by
    obtain ⟨x⟩ := hM
    obtain ⟨y,hy,-⟩ := hcov x
    exact ⟨y,hy⟩)
  let χ (n : ℕ) : OpenPartialHomeomorph M E := chartAt E (f n)
  have hχ (n) : χ n ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have hc (x : M) : ∃ n, x ∈ (χ n).source := by
    obtain ⟨_,⟨n,rfl⟩,hx⟩ := hcov x
    exact ⟨n,hx⟩
  let N (x : M) : ℕ := Nat.find (hc x)
  have hN (x) : x ∈ (χ (N x)).source := Nat.find_spec (hc x)
  have hNm : Measurable N := measurable_find hc fun n => (χ n).open_source.measurableSet
  have he (p : ℝ × M) (hp : p.1 ∈ J.carrier) := chart_frame D (hχ (N p.2)) hp (hN p.2) b
  let c (p : ℝ × M) : Basis (Fin 3) ℝ E := if hp : p.1 ∈ J.carrier then (he p hp).choose else b
  have hc1 (p) (hp : p.1 ∈ J.carrier) : c p = (he p hp).choose := dif_pos hp
  refine ⟨⟨c,fun p hp => ?_,fun i ξ hξ => ?_⟩⟩
  · rw [hc1 p hp]
    exact (he p hp).choose_spec.2
  · refine Hilbert.Sections.measurable_cover
      (fun n => {p : ↥(J.carrier ×ˢ ξ.source) | N p.val.2 = n}) (fun n =>
        (hNm.comp (measurable_snd.comp measurable_subtype_coe)) (measurableSet_singleton n))
          (fun p => ⟨_,rfl⟩) fun n => ?_
    have key := chart_borel D (hχ n) hξ b i
      (W := {p : ↥(J.carrier ×ˢ ξ.source) | N p.val.2 = n}) fun q hq => by
        have h : N q.val.2 = n := hq
        rw [← h]
        exact hN q.val.2
    refine Eq.mp (congrArg Measurable (funext ?_)) key
    rintro ⟨⟨p,hp⟩,hn⟩
    have hn' : N p.2 = n := hn
    subst hn'
    have h1 := (he p hp.1).choose_spec.1 i
    have h2 := transition_apply (hχ (N p.2)) (hN p.2) hξ hp.2
      (Ortho.triple b (D.spatialIn (χ (N p.2)) (coords (χ (N p.2)) p)) i)
    refine h2.trans ?_
    rw [← h1]
    exact congrArg (fun c : Basis (Fin 3) ℝ E =>
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ξ p.2 : E →L[ℝ] E) (c i)) (hc1 p hp.1).symm

end Existence
end Curvature.TransportCap
