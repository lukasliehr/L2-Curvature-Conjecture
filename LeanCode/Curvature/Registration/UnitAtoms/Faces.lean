import Curvature.Registration.ReferenceSlab

/-!
# Restriction of every retained face measure

For `st:global-maximal:reference` and `st:fd188-1:unit-atoms`, the
open cut in the representation and the full optical phase have the
same level set on every retained slice. Both induce the same area
there, so their lapse-weighted measures agree at every level value.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSources

open Harmonic (X)
open Angular (Sphere)
open Coarea NullSetting

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D" => 𝓘(ℝ,Plane)
local notation "b₂" => (EuclideanSpace.basisFun (Fin 2) ℝ)

section Area

variable {N : Type*} [TopologicalSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]

private theorem volume_eq [ChartedSpace Plane N] [IsManifold D ∞ N]
    {g g' : BilinearField D N} (h : SmoothMetric D g) (h' : SmoothMetric D g') (he : g = g') :
    h.volumeMeasure b₂ = h'.volumeMeasure b₂ := by subst g'; rfl

variable [ChartedSpace X N] [IsManifold S ∞ N]

private def onSlice {g : BilinearField S N} (hg : IsRiemannian S g)
    {Z : Set N} (hZ : IsEmbeddedSlice (V := X) ℝ Plane Z) (f : N → ℝ≥0∞) :=
  letI := hZ.charted
  letI := hZ.manifold
  ∫⁻ p, f p.val ∂(hZ.smooth_metric_of_positive hg).toSmoothMetric.volumeMeasure b₂

private theorem onSlice_eq {g g' : BilinearField S N} (hg : IsRiemannian S g)
    (hg' : IsRiemannian S g') {Z Z' : Set N} (hZ : IsEmbeddedSlice (V := X) ℝ Plane Z)
    (hZ' : IsEmbeddedSlice (V := X) ℝ Plane Z') (f : N → ℝ≥0∞) (he : g = g') (hz : Z = Z') :
    onSlice hg hZ f = onSlice hg' hZ' f := by subst g' Z'; rfl

end Area

section Temporal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold A ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField A M} {J : Time.Domain} {t u : M → ℝ}
    {L : J → Type*} [∀ r, TopologicalSpace (L r)] [∀ r, ChartedSpace X (L r)]
    {j : ∀ r, L r → M} (h : NullSetting (V := X) A g J t L j u)
    [∀ r, IsManifold S ∞ (L r)] [∀ r, MeasurableSpace (L r)] [∀ r, BorelSpace (L r)]
    [∀ r, SecondCountableTopology (L r)]

private theorem sectionIntegral (r : J) (v : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂h.sectionMeasure r.val v) =
      onSlice (h.toTemporalSlab.slice_metric r) (h.embedded r v) (f ∘ j r) := by
  letI := (h.embedded r v).charted
  letI := (h.embedded r v).manifold
  rw [h.lintegral_section _ _ hf,area,onSlice, volume_eq (h.section_metric r v).toSmoothMetric
    ((h.embedded r v).smooth_metric_of_positive (h.toTemporalSlab.slice_metric r)).toSmoothMetric
      (h.section_metric_eq r v)]
  rfl

end Temporal

variable {terminal : Bool} {R : UnitSlab terminal}
    {n : ℕ} {ph : Fin n → UnitPhase R} {G : UnitSources ph}
    {C₀ : ℝ} {P : Cartan.PhaseFamily R.cartan C₀ G.ν} (h : G.Retains P)
    (γ : G.Γ) (θ : Sphere) (v : ℝ)

attribute [local instance] UnitPhase.leafCountable

include h in
theorem Retains.section_eq (hi : (interior (P.cut γ)).Nonempty) (r : P.timeDomain γ hi)
    {f : R.M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.val ∂(P.faceSetting γ θ hi).sectionMeasure r.val v) =
      ∫⁻ p, f p ∂((G.phase γ).setting θ).sectionMeasure r.val v := by
  refine (sectionIntegral (P.faceSetting γ θ hi) r v (hf.comp measurable_subtype_coe)).trans
    (Eq.trans ?_ (sectionIntegral ((G.phase γ).setting θ) (P.index γ hi r) v hf).symm)
  refine onSlice_eq _ _ _ _ _ (P.leaf_metric γ hi r) ?_
  ext x
  have ht : R.τ x.val ∈ G.cut γ := by
    rw [x.property,← h.cut_eq]
    exact interior_subset r.property
  change (_ ∧ P.u γ θ x.val = v) ↔ (_ ∧ (G.phase γ).u θ x.val = v)
  rw [h.u γ θ x.val ht]

theorem face_lintegral {f : R.M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.val ∂G.faceMeasure γ θ v) =
      ∫⁻ r in interior (G.cut γ), ∫⁻ p, f p * ENNReal.ofReal (R.n p)
        ∂((G.phase γ).setting θ).sectionMeasure r v := by
  let H := (G.phase γ).setting θ
  let I := interior (G.cut γ)
  let W := R.τ ⁻¹' I
  have hw : MeasurableSet W := isOpen_interior.measurableSet.preimage
    R.slab.clock_smooth.continuous.measurable
  have hn := R.slab.slab.lapse_continuous.measurable.ennreal_ofReal
  have hh : I ⊆ R.J.carrier := interior_subset.trans inter_subset_left
  rw [faceMeasure,← lintegral_indicator (show MeasurableSet
    {p : (G.phase γ).face θ v | R.τ p.val ∈ I} from hw.preimage measurable_subtype_coe)]
  have he (p : (G.phase γ).face θ v) :
      {q : (G.phase γ).face θ v | R.τ q.val ∈ I}.indicator (fun q => f q.val) p =
        W.indicator f p.val := rfl
  simp_rw [he]
  rw [UnitPhase.μL,H.nuL_ambient v (hf.indicator hw),
    ← Measure.restrict_restrict_of_subset hh,← lintegral_indicator isOpen_interior.measurableSet]
  apply setLIntegral_congr_fun R.J.connected.measurableSet
  intro r hr
  let a : R.J := ⟨r,hr⟩
  refine (H.lintegral_section a v ((hf.indicator hw).mul hn)).trans ?_
  by_cases hi : r ∈ I
  · rw [indicator_of_mem hi]
    refine Eq.trans ?_ (H.lintegral_section a v (hf.mul hn)).symm
    refine lintegral_congr fun p => ?_
    have hp : H.sectionInclusion a v p ∈ W := by
      change R.τ (H.sectionInclusion a v p) ∈ I
      rw [NullSetting.sectionInclusion,Function.comp_apply,H.toTemporalSlab.level]
      exact hi
    simp only [Pi.mul_apply,indicator_of_mem hp]
  · rw [indicator_of_notMem hi]
    refine (lintegral_congr fun p => ?_).trans lintegral_zero
    have hp : H.sectionInclusion a v p ∉ W := by
      change R.τ (H.sectionInclusion a v p) ∉ I
      rw [NullSetting.sectionInclusion,Function.comp_apply,H.toTemporalSlab.level]
      exact hi
    simp only [Pi.mul_apply,indicator_of_notMem hp,zero_mul]

include h in
theorem Retains.face_integral {f : R.M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.val ∂P.faceMeasure γ θ v) = ∫⁻ p, f p.val ∂G.faceMeasure γ θ v := by
  rw [face_lintegral γ θ v hf,← h.cut_eq]
  by_cases hi : (interior (P.cut γ)).Nonempty
  · let Q := P.faceSetting γ θ hi
    rw [P.face_apply _ _ hi]
    refine (Q.nuL_ambient v (hf.comp measurable_subtype_coe)).trans ?_
    refine setLIntegral_congr_fun isOpen_interior.measurableSet fun r hr => ?_
    have hn := R.slab.slab.lapse_continuous.measurable.ennreal_ofReal
    refine Eq.trans ?_ (h.section_eq γ θ v hi ⟨r,hr⟩ (hf.mul hn))
    refine lintegral_congr fun p => ?_
    exact congrArg (fun x => f p.val * ENNReal.ofReal x) (P.lapse_eq γ p)
  · rw [P.face_empty _ _ hi,lintegral_zero_measure,not_nonempty_iff_eq_empty.mp hi,
      setLIntegral_empty]

include h in
theorem Retains.face_measure :
    (P.faceMeasure γ θ v).map Subtype.val = (G.faceMeasure γ θ v).map Subtype.val := by
  ext B hB
  have hf : Measurable (B.indicator (1 : R.M → ℝ≥0∞)) := measurable_const.indicator hB
  rw [← lintegral_indicator_one hB,← lintegral_indicator_one hB,lintegral_map hf measurable_subtype_coe,
    lintegral_map hf measurable_subtype_coe]
  exact h.face_integral γ θ v hf

theorem terminal_cut {R : UnitSlab true} {ph : Fin n → UnitPhase R}
    (G : UnitSources ph) (γ : G.Γ) : G.cut γ = Icc (-1) (G.birth γ).val := by
  have hh : (G.birth γ).val ∈ Icc (-1:ℝ) 0 := (G.birth γ).property
  ext t
  change (t ∈ Icc (-1:ℝ) 0 ∧ 0 ≤ (-1:ℝ) * (t - (G.birth γ).val)) ↔ _
  rw [mem_Icc,mem_Icc,neg_one_mul,neg_sub,sub_nonneg]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hh.2⟩,h.2⟩⟩

theorem forward_cut {R : UnitSlab false} {ph : Fin n → UnitPhase R}
    (G : UnitSources ph) (γ : G.Γ) : G.cut γ = Icc (G.birth γ).val 1 := by
  have hh : (G.birth γ).val ∈ Icc (0:ℝ) 1 := (G.birth γ).property
  ext t
  change (t ∈ Icc (0:ℝ) 1 ∧ 0 ≤ (1:ℝ) * (t - (G.birth γ).val)) ↔ _
  rw [mem_Icc,mem_Icc,one_mul,sub_nonneg]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hh.1.trans h.1,h.2⟩,h.1⟩⟩

end Curvature.Registration.UnitSources
