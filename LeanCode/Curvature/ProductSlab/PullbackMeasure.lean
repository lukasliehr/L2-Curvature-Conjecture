import Curvature.Atoms.Sheet.SameRange
import Curvature.ProductSlab.PullbackPhase

/-!
# Restriction of the level measures

For `st:fd156-1:faces`. Along an embedded local isometry onto the part of a slab over a smaller
interval, the sections of a level are embedded surfaces with the same range as the sections of the
slab. Hence their areas agree and the level measure `n dt dA` is the restricted level measure.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ProductSlab.Etale

open Coarea (NullSetting)
open Coarea.NullSetting (Plane)

variable {E H M F K N V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {Φ : N → M}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField I M} {t u : M → ℝ} (h : Etale J I Φ)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {D D' : Time.Domain} {P : D → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {P' : D' → Type*}
    [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace V' (P' r)] {j' : ∀ r, P' r → N}
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)]
    [∀ r, IsManifold 𝓘(ℝ,V') ∞ (P' r)] [∀ r, MeasurableSpace (P' r)] [∀ r, BorelSpace (P' r)]
    [∀ r, SecondCountableTopology (P' r)]

local notation "D₂" => 𝓘(ℝ,Plane)

private theorem volume_congr {Q : Type*} [TopologicalSpace Q] [ChartedSpace Plane Q]
    [IsManifold D₂ ∞ Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    {G G' : BilinearField D₂ Q} (hg : IsRiemannian D₂ G) (hg' : IsRiemannian D₂ G')
    (he : G = G') : hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) =
      hg'.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  subst G'
  rfl

omit [SecondCountableTopology M] in
/-- A section area is carried by its time. -/
theorem level_time (n : NullSetting (V := V) I g D t P j u) (r : D) (c : ℝ) :
    ∀ᵐ p ∂n.sectionMeasure r.val c, t p = r.val := by
  have hm : MeasurableSet {p | t p = r.val} :=
    (isClosed_eq n.clock.continuous continuous_const).measurableSet
  rw [n.sectionMeasure_eq]
  refine (ae_map_iff (n.section_embedding r c).continuous.measurable.aemeasurable hm).mpr
    (Eventually.of_forall fun q => ?_)
  have hq : n.sectionInclusion r c q ∈ n.sectionSet r.val c := by
    rw [← n.section_range]
    exact mem_range_self q
  exact hq.1

variable (n : NullSetting (V := V) I g D t P j u)
    (n' : NullSetting (V := V') J (inducedField J I Φ g) D' (t ∘ Φ) P' j' (u ∘ Φ))
    (he : Topology.IsEmbedding Φ) (hD : D'.carrier ⊆ D.carrier)
    (hr : ∀ p, t p ∈ D'.carrier → p ∈ range Φ)

include h n n' he hD hr

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- The section areas of the restriction are the areas in the slab. -/
theorem section_measure (r : D') (c : ℝ) :
    (n'.sectionMeasure r.val c).map Φ = n.sectionMeasure r.val c := by
  let r' : D := ⟨r.val,hD r.property⟩
  letI := (n'.embedded r c).charted
  letI := (n'.embedded r c).manifold
  letI := (n.embedded r' c).charted
  letI := (n.embedded r' c).manifold
  let i : n'.sectionDomain r c → M := Φ ∘ n'.sectionInclusion r c
  have hi : ContMDiff D₂ I ∞ i := h.smooth.comp (n'.section_smooth r c)
  have ei : Topology.IsEmbedding i := he.comp (n'.section_embedding r c)
  have hd (q : n'.sectionDomain r c) := mfderiv_comp q (h.mdiff (n'.sectionInclusion r c q))
    ((n'.section_smooth r c).mdifferentiable (by simp) q)
  have di (q : n'.sectionDomain r c) : Function.Injective (mfderiv D₂ I i q) := by
    rw [hd]
    exact (h.invertible _).injective.comp (n'.section_injective r c q)
  have hG : inducedField D₂ J (n'.sectionInclusion r c) (inducedField J I Φ g) =
      inducedField D₂ I i g := by
    funext q
    ext v w
    exact congrArg₂ (fun x y => g (i q) x y) (DFunLike.congr_fun (hd q) v).symm
      (DFunLike.congr_fun (hd q) w).symm
  have hg : IsRiemannian D₂ (inducedField D₂ I i g) := hG ▸ n'.section_metric r c
  have hs : range i = range (n.sectionInclusion r' c) := by
    rw [range_comp,n'.section_range,n.section_range]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      obtain ⟨q,rfl⟩ := hr p (by rw [hp.1]; exact r.property)
      exact ⟨q,hp,rfl⟩
  obtain ⟨e,h₁,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 2) ℝ) hi
    (n.section_smooth r' c) ei (n.section_embedding r' c) di (n.section_injective r' c) hs hg
    (n.section_metric r' c)
  have hA : n'.area r c = hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    volume_congr (n'.section_metric r c) hg hG
  rw [n'.sectionMeasure_eq r,show n.sectionMeasure r.val c = _ from n.sectionMeasure_eq r' c,
    Measure.map_map he.continuous.measurable (n'.section_embedding r c).continuous.measurable,hA]
  exact (congrArg (fun k => Measure.map k
    (hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ))) h₁.symm).trans
    ((Measure.map_map (n.section_embedding r' c).continuous.measurable
      e.continuous.measurable).symm.trans
      (congrArg (Measure.map (n.sectionInclusion r' c)) hm.map_eq))

/-- The level measure `n dt dA` of the restriction is the restricted level measure. -/
theorem level_measure (c : ℝ) : ((n'.nuL c).map Subtype.val).map Φ =
    ((n.nuL c).map Subtype.val).restrict {p | t p ∈ D'.carrier} := by
  have hDm : MeasurableSet D'.carrier := D'.connected.measurableSet
  have hD' : MeasurableSet {p | t p ∈ D'.carrier} := n.clock.continuous.measurable hDm
  have hΦ : Measurable Φ := he.continuous.measurable
  have hn : Measurable fun p => ENNReal.ofReal (n.n p) :=
    n.toTemporalSlab.lapse_continuous.measurable.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfi := hf.indicator hD'
  let G (r : ℝ) : ℝ≥0∞ := ∫⁻ p, f p * ENNReal.ofReal (n.n p) ∂n.sectionMeasure r c
  have hl : (∫⁻ p, f p ∂((n'.nuL c).map Subtype.val).map Φ) = ∫⁻ r in D'.carrier, G r := by
    refine (lintegral_map hf hΦ).trans
      ((lintegral_map (hf.comp hΦ) measurable_subtype_coe).trans ?_)
    refine (n'.nuL_ambient c (hf.comp hΦ)).trans ?_
    refine setLIntegral_congr_fun hDm fun r hr' => ?_
    refine Eq.trans ?_ (congrArg (fun μ => ∫⁻ p, f p * ENNReal.ofReal (n.n p) ∂μ)
      (h.section_measure n n' he hD hr ⟨r,hr'⟩ c))
    refine Eq.trans ?_ (lintegral_map (f := fun p => f p * ENNReal.ofReal (n.n p)) (hf.mul hn)
      hΦ).symm
    refine lintegral_congr fun p => congrArg (fun x => f (Φ p) * ENNReal.ofReal x) ?_
    exact h.lapse n.metric.toSmoothMetric n.smooth_t p
  have hr₁ : (∫⁻ p in {p | t p ∈ D'.carrier}, f p ∂((n.nuL c).map Subtype.val)) =
      ∫⁻ r in D.carrier, D'.carrier.indicator G r := by
    rw [← lintegral_indicator hD',lintegral_map hfi measurable_subtype_coe]
    refine (n.nuL_ambient c hfi).trans ?_
    refine setLIntegral_congr_fun D.connected.measurableSet fun r hr' => ?_
    by_cases hk : r ∈ D'.carrier
    · rw [indicator_of_mem hk]
      refine lintegral_congr_ae ?_
      filter_upwards [level_time n ⟨r,hr'⟩ c] with p hp
      rw [indicator_of_mem (show p ∈ {p | t p ∈ D'.carrier} by rw [mem_setOf_eq,hp]; exact hk)]
    · rw [indicator_of_notMem hk]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [level_time n ⟨r,hr'⟩ c] with p hp
      rw [indicator_of_notMem (show p ∉ {p | t p ∈ D'.carrier} by
        rw [mem_setOf_eq,hp]; exact hk),zero_mul]
  rw [hl,hr₁,lintegral_indicator hDm,Measure.restrict_restrict hDm,inter_eq_left.mpr hD]

end Curvature.ProductSlab.Etale
