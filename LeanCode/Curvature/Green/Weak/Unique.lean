import Curvature.Green.Weak.Local

/-!
# Uniqueness on an arbitrary open subset

For `st:green:conventions` (3), restrict the preferred charts to the
given open set before choosing a countable subcover. This way uniqueness
makes no assertion off that open set, even for an empty domain.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (ae_chart_iff)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {O U : Set M} {f f' : M → ℝ} {q q' : Covector M}
    {χ : OpenPartialHomeomorph M X}

omit [IsManifold I ∞ M] in
theorem entries_ext (hχ : χ ∈ maximalAtlas I ∞ M) {y : X} (hy : y ∈ χ.target)
    (he : ∀ i, entries χ q y i = entries χ q' y i) : q (χ.symm y) = q' (χ.symm y) := by
  let L : X →L[ℝ] TangentSpace I (χ.symm y) := mfderiv I I χ.symm y
  have hs : Function.Surjective L := by
    unfold L
    obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
    rw [χ.left_inv hp]
    exact (Atlas.differential hχ hp).symm.surjective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := hs w
  rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (he i)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {hg : IsRiemannian I g}

theorem ae_of_charts_on (hg : IsRiemannian I g) (ho : IsOpen O) {P : M → Prop}
    (h : ∀ χ ∈ maximalAtlas I ∞ M, χ.source ⊆ O →
      ∀ᵐ y ∂volume.restrict χ.target, P (χ.symm y)) :
    ∀ᵐ x ∂(volumeMeasure hg).restrict O, P x := by
  let c := fun p : M => (chartAt X p).restrOpen O ho
  have hc (p) : c p ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    have hh := chart_mem_maximalAtlas («I» := I) (n := ∞) p
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hh).mono inter_subset_left,
      (contMDiffOn_symm_of_mem_maximalAtlas hh).mono inter_subset_left⟩
  let S := fun p => (c p).source
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable S (fun p => (c p).open_source)
  have hu : ⋃ p, S p = O := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).elim fun _ ha => ha.2,
      fun hx => mem_iUnion.mpr ⟨x,mem_chart_source X x,hx⟩⟩
  have hp (p) : ∀ᵐ x ∂(volumeMeasure hg).restrict (S p), P x :=
    (ae_chart_iff hg (hc p)).mpr (h _ (hc p) inter_subset_right)
  have hh := (ae_restrict_biUnion_iff S ht P).mpr fun p _ => hp p
  rwa [he,hu] at hh

theorem WeakDifferential.mono (h : WeakDifferential hg O f q) (hu : IsOpen U) (hs : U ⊆ O) :
    WeakDifferential hg U f q :=
  ⟨hu,h.value.mono hs,h.differential.mono hs,fun χ hχ hU => h.chart χ hχ (hU.trans hs)⟩

theorem WeakDifferential.unique_of_ae (h : WeakDifferential hg O f q)
    (h' : WeakDifferential hg O f' q') (he : f =ᵐ[(volumeMeasure hg).restrict O] f') :
    ∀ᵐ x ∂(volumeMeasure hg).restrict O, q x = q' x := by
  apply ae_of_charts_on hg h.isOpen
  intro χ hχ hs
  have h₀ := (ae_chart_iff hg hχ).mp (ae_restrict_of_ae_restrict_of_subset hs he)
  have hh (i : Fin 3) : (fun y => entries χ q y i) =ᵐ[volume.restrict χ.target]
      fun y => entries χ q' y i :=
    ((h.chart χ hχ hs i).congr h₀ EventuallyEq.rfl).unique (h'.chart χ hχ hs i)
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet,ae_all_iff.mpr hh] with y hy hy'
  exact entries_ext hχ hy hy'

theorem WeakDifferential.unique (h : WeakDifferential hg O f q)
    (h' : WeakDifferential hg O f q') :
    ∀ᵐ x ∂(volumeMeasure hg).restrict O, q x = q' x :=
  h.unique_of_ae h' EventuallyEq.rfl

end Curvature.Green
