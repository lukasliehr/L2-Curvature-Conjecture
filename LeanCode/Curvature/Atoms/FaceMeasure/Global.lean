import Curvature.Atoms.FaceMeasure.Local

/-!
# Disintegration of the null face measure

Part 16, Lemma 105.1 (`st:fb156-1:face-measure`). Sum the local
identities over disjoint Borel pieces covering the interior. Both actual
cap areas are retained in the section function, although their times
carry zero Lebesgue measure.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace
open Bel.Boundary
local notation "A" => 𝓡∂ 3

section Countable

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

private theorem assemble (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (μ : Measure M) (ν : Measure ℝ) (κ : ℝ → Measure M) (f w : M → ℝ≥0∞)
    (h : ∀ i B, MeasurableSet B → B ⊆ U i →
      Measurable (fun s => ∫⁻ p in B, w p ∂κ s) ∧
      (∫⁻ p in B, f p ∂μ) = ∫⁻ s, ∫⁻ p in B, w p ∂κ s ∂ν) :
    Measurable (fun s => ∫⁻ p in ⋃ i, U i, w p ∂κ s) ∧
    (∫⁻ p in ⋃ i, U i, f p ∂μ) = ∫⁻ s, ∫⁻ p in ⋃ i, U i, w p ∂κ s ∂ν := by
  obtain ⟨D,hd,he⟩ := isOpen_iUnion_countable U ho
  by_cases hn : D.Nonempty
  · obtain ⟨k,rfl⟩ := hd.exists_eq_range hn
    let V := fun n => U (k n)
    let B := disjointed V
    have hm (n) : MeasurableSet (B n) := MeasurableSet.disjointed
      (fun i => (ho (k i)).measurableSet) n
    have hb : (⋃ n, B n) = ⋃ i, U i := iUnion_disjointed.trans (by simpa [V] using he)
    let G (n : ℕ) (s : ℝ) := ∫⁻ p in B n, w p ∂κ s
    have hg (n : ℕ) : Measurable (G n) ∧
        (∫⁻ p in B n, f p ∂μ) = ∫⁻ s, G n s ∂ν :=
      h _ _ (hm n) (disjointed_subset V n)
    have hsum (s : ℝ) : (∫⁻ p in ⋃ i, U i, w p ∂κ s) = ∑' n, G n s := by
      rw [← hb]
      exact lintegral_iUnion hm (disjoint_disjointed V) w
    simp_rw [hsum]
    refine ⟨Measurable.tsum (fun n => (hg n).1), ?_⟩
    rw [← hb, lintegral_iUnion hm (disjoint_disjointed V),
      lintegral_tsum (fun n => (hg n).1.aemeasurable)]
    exact tsum_congr fun n => (hg n).2
  · rw [not_nonempty_iff_eq_empty.mp hn] at he
    have hz : (⋃ i, U i) = ∅ := by simpa using he.symm
    simp [hz]

end Countable

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {p : M} (C : Adapted A p (t ∘ j)) {f : M → ℝ≥0∞}

local notation "n" => (lapse J g t ∘ j)

/-- The absolute transverse density of Lemma 19.23 for the unique
clock-normalized field. -/
def faceMeasure : Measure M := h.surface.measure h.normalized

theorem boundary_null : h.faceMeasure ((A).boundary M) = 0 :=
  h.surface.boundary_null h.normalized (halfSpace_boundary_null 3)

theorem cap_null {s : ℝ} (hs : s = a ∨ s = b) :
    h.faceMeasure {p | t (j p) = s} = 0 := by
  refine measure_mono_null (fun q hq => (h.boundary_iff q).mpr ?_) h.boundary_null
  exact (congrArg (fun u => u = a ∨ u = b) (show t (j q) = s from hq)).mpr hs

private theorem patch (hf : Measurable f) (B : Set M) (hm : MeasurableSet B)
    (hs : B ⊆ C.e.source) :
    Measurable (fun s => ∫⁻ q in B, f q * ENNReal.ofReal (n q) ∂h.slice s) ∧
    (∫⁻ q in B, f q ∂h.faceMeasure) =
      ∫⁻ s in Icc a b, ∫⁻ q in B, f q * ENNReal.ofReal (n q) ∂h.slice s := by
  let w := fun q => B.indicator f q * ENNReal.ofReal (n q)
  let G := fun s => ∫⁻ q, w q ∂sliceArea C.e.symm C.Y (Bel.Boundary.area g j C) s
  have hw : Measurable w := (hf.indicator hm).mul h.slicing.continuous.measurable.ennreal_ofReal
  have hu : Function.support w ⊆ C.e.source := by
    intro q hq
    apply hs
    by_contra hb
    exact hq (by simp [w,hb])
  obtain ⟨_,he,hG⟩ := h.slicing.disintegrate h.surface C h.normalized (hf.indicator hm)
  have he' : (∫⁻ q in B, f q ∂h.faceMeasure) = ∫⁻ s in Ioo C.a C.b, G s := by
    rw [lintegral_indicator hm, Measure.restrict_restrict_of_subset hs] at he
    exact he
  have hg (s : ℝ) : (∫⁻ q in B, f q * ENNReal.ofReal (n q) ∂h.slice s) =
      (Ioo C.a C.b).indicator G s := by
    rw [← lintegral_indicator hm]
    have hw' : B.indicator (fun q => f q * ENNReal.ofReal (n q)) = w :=
      funext fun _ => indicator_mul_left _ _ (fun q => ENNReal.ofReal (n q))
    rw [hw']
    by_cases hI : s ∈ Ioo C.a C.b
    · rw [indicator_of_mem hI, h.local_section C hI hw hu]
      exact (Bel.Boundary.slice_integral C.openY C.continuous
        (h.slicing.area_continuous h.surface C h.normalized) hI hw).symm
    · rw [indicator_of_notMem hI, h.slice_integral s hw]
      refine Eq.trans (lintegral_congr (fun q => ?_)) lintegral_zero
      by_contra hn
      have hq := hu hn
      have ht : (C.e q.val).1 = s := (C.first _ hq).trans q.property
      exact hI ((congrArg (· ∈ Ioo C.a C.b) ht).mp
        ((Bel.LevelCoordinate.Chart.target C).le (C.e.map_source hq)).1)
  simp_rw [hg]
  constructor
  · obtain ⟨K,hK,hi,ho⟩ := extend_chart measurableSet_Ioo hG
    have heq : (Ioo C.a C.b).indicator G = K := by
      funext s
      by_cases hI : s ∈ Ioo C.a C.b
      · exact (indicator_of_mem hI _).trans (hi ⟨s,hI⟩).symm
      · exact (indicator_of_notMem hI _).trans (ho s hI).symm
    rw [heq]
    exact hK
  · rw [lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset ((h.interval_subset C).trans Ioo_subset_Icc_self)]
    exact he'

theorem coarea (hf : Measurable f) :
    Measurable (fun s => ∫⁻ q, f q * ENNReal.ofReal (n q) ∂h.slice s) ∧
    (∫⁻ q, f q ∂h.faceMeasure) =
      ∫⁻ s in Icc a b, ∫⁻ q, f q * ENNReal.ofReal (n q) ∂h.slice s := by
  let U := fun X : Σ p : M, Adapted A p (t ∘ j) => X.2.e.source
  have hc : (⋃ X, U X) = (A).interior M := by
    refine le_antisymm (iUnion_subset fun X q hq => ?_) ?_
    · apply (h.interior_iff q).mpr
      apply h.interval_subset X.2
      exact (congrArg (· ∈ Ioo X.2.a X.2.b) (X.2.first q hq)).mp
        ((Bel.LevelCoordinate.Chart.target X.2).le (X.2.e.map_source hq)).1
    · intro q hq
      obtain ⟨D⟩ := h.adapted hq
      exact mem_iUnion.mpr ⟨⟨q,D⟩, D.mem⟩
  let w := fun q => f q * ENNReal.ofReal (n q)
  obtain ⟨hm,he⟩ := assemble U (fun X => X.2.e.open_source) h.faceMeasure
    (volume.restrict (Icc a b)) h.slice f w (fun X => h.patch X.2 hf)
  rw [hc] at hm he
  have hu : MeasurableSet ((A).interior M) := ((A).isOpen_interior one_ne_zero).measurableSet
  have hw : Measurable w := hf.mul h.slicing.continuous.measurable.ennreal_ofReal
  let D := ({a,b} : Set ℝ)
  have hd : D.Finite := (finite_singleton b).insert a
  have heq (s : ℝ) (hs : s ∉ D) :
      (∫⁻ q in (A).interior M, w q ∂h.slice s) = ∫⁻ q, w q ∂h.slice s := by
    rw [← lintegral_indicator hu, h.slice_integral s (hw.indicator hu), h.slice_integral s hw]
    refine lintegral_congr fun q => indicator_of_mem ?_ _
    by_contra hn
    have hq := h.boundary q.val (((A).isBoundaryPoint_iff_not_isInteriorPoint q.val).mpr hn)
    exact hs ((congrArg (fun u => u = a ∨ u = b) q.property).mp hq)
  constructor
  · apply measurable_of_measurable_on_compl_finite D hd
    convert hm.comp (measurable_subtype_coe (p := fun s => s ∈ Dᶜ)) using 1
    exact funext fun s => (heq s s.property).symm
  · have hfull : h.faceMeasure.restrict ((A).interior M) = h.faceMeasure := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      change h.faceMeasure ((A).interior M)ᶜ = 0
      rw [ModelWithCorners.compl_interior, h.boundary_null]
    rw [hfull] at he
    refine he.trans (lintegral_congr_ae ?_)
    have hx : ∀ᵐ s : ℝ, s ∉ D := by simpa [ae_iff] using hd.measure_zero volume
    exact ae_restrict_of_ae (hx.mono heq)

/-- The statement using the actual surface area on every fibre, including
the two caps and any empty sections. -/
theorem disintegrate (hf : Measurable f) :
    Measurable (fun s => ∫⁻ q, f q.val * ENNReal.ofReal (n q.val) ∂h.area s) ∧
    (∫⁻ q, f q ∂h.faceMeasure) =
      ∫⁻ s in Icc a b, ∫⁻ q, f q.val * ENNReal.ofReal (n q.val) ∂h.area s := by
  have hw : Measurable (fun q => f q * ENNReal.ofReal (n q)) :=
    hf.mul h.slicing.continuous.measurable.ennreal_ofReal
  have H := h.coarea hf
  simp_rw [h.slice_integral _ hw] at H
  exact H

end Curvature.Atoms.NullFace
