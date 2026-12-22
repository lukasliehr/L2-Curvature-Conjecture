import Curvature.Optical.ShortNull.Surface.Basic

/-!
# The induced area of a surface with a chart

Definition `st:short-null:setting` (3). The area is the pushforward of the density in the
chart. It does not depend on the chart and agrees with the Riemannian measure of every
realization of the surface as a smooth embedded manifold.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (Comparable X)

/-- Restriction of square integrable classes along an embedding of the measure space. -/
def pullLp (𝕂 : Type*) [RCLike 𝕂] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hφ : MeasurableEmbedding φ) (μ : Measure α) :
    Lp 𝕂 2 (μ.map φ) ≃ₗᵢ[𝕂] Lp 𝕂 2 μ :=
  have hp : MeasurePreserving φ μ (μ.map φ) := ⟨hφ.measurable,rfl⟩
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ 𝕂 φ hp) fun u => by
    obtain ⟨v,hv,he⟩ := hφ.exists_stronglyMeasurable_extend (Lp.stronglyMeasurable u)
      fun _ => ⟨0⟩
    have hm : MemLp v 2 (μ.map φ) := by
      rw [hφ.memLp_map_measure_iff,he]
      exact Lp.memLp u
    refine ⟨hm.toLp v,Lp.ext ((Lp.coeFn_compMeasurePreserving (hm.toLp v) hp).trans ?_)⟩
    exact (hp.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans (.of_eq he)

theorem pullLp_ae {𝕂 : Type*} [RCLike 𝕂] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hφ : MeasurableEmbedding φ) {μ : Measure α} (u : Lp 𝕂 2 (μ.map φ)) :
    ⇑(pullLp 𝕂 hφ μ u) =ᵐ[μ] u ∘ φ :=
  Lp.coeFn_compMeasurePreserving u ⟨hφ.measurable,rfl⟩

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

local notation "𝓟" => 𝓘(ℝ,X)

namespace SurfaceChart

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ N] {g : BilinearField I N} {P : Set N}
    {C C₁ C₂ : ℝ} (S : SurfaceChart I g P C) (S₁ : SurfaceChart I g P C₁)
    (S₂ : SurfaceChart I g P C₂) [MeasurableSpace N] [BorelSpace N]

/-- The induced area of the surface, as a Borel measure of the ambient manifold. -/
def area : Measure N := S.plane.μ.map S.map

theorem measurable_map : Measurable S.map :=
  S.smooth.continuous.measurable

theorem preserving : MeasurePreserving S.map S.plane.μ S.area := ⟨S.measurable_map,rfl⟩

/-- The area formula in the chart, for every Borel integrand. -/
theorem lintegral_area {f : N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂S.area = ∫⁻ y, f (S.map y) * ENNReal.ofReal (S.plane.ρ y) := by
  rw [area,lintegral_map hf S.measurable_map,Comparable.μ,lintegral_withDensity_eq_lintegral_mul]
  · exact lintegral_congr fun y => mul_comm _ _
  · exact S.plane.density_smooth.continuous.measurable.ennreal_ofReal
  · exact hf.comp S.measurable_map

/-- The area does not depend on the chart. -/
theorem area_eq : S₁.area = S₂.area := by
  rw [area,← S₁.transition_comp S₂,← Measure.map_map S₂.measurable_map
    (S₁.transition S₂).preserving.measurable,(S₁.transition S₂).preserving.map_eq,area]

/-- The area is the Riemannian measure of every realization of the surface. -/
theorem area_realization {Q : Type*} [TopologicalSpace Q] [ChartedSpace X Q] [IsManifold 𝓟 ∞ Q]
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] {i : Q → N}
    (hi : ContMDiff 𝓟 I ∞ i) (he : Topology.IsEmbedding i) (hr : range i = P)
    (hd : ∀ q, Function.Injective (mfderiv 𝓟 I i q)) (hg : SmoothMetric 𝓟 (inducedField 𝓟 I i g))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ X) :
    S.area = (hg.volumeMeasure b).map i := by
  obtain ⟨φ,hφ⟩ := exists_reparam S.smooth S.embedding S.immersion hi he hd
    (S.range_eq.trans hr.symm)
  have hc : i ∘ φ = S.map := funext hφ
  have h := Transport.metric_volume φ S.plane.riemannian.toSmoothMetric hg (funext fun x => by
    ext u v
    have hd : mfderiv 𝓟 I (i ∘ φ) x = (mfderiv 𝓟 I i (φ x)).comp (mfderiv 𝓟 𝓟 φ x) :=
      mfderiv_comp x (hi.mdifferentiable (by simp) _) (φ.contMDiff.mdifferentiable (by simp) x)
    have h (w : X) : (mfderiv 𝓟 I (i ∘ φ) x w : TangentSpace I (i (φ x))) =
        mfderiv 𝓟 I i (φ x) (mfderiv 𝓟 𝓟 φ x w) := DFunLike.congr_fun hd w
    change g (i (φ x)) (mfderiv 𝓟 I i (φ x) (mfderiv 𝓟 𝓟 φ x u))
        (mfderiv 𝓟 I i (φ x) (mfderiv 𝓟 𝓟 φ x v)) =
      g (S.map x) (mfderiv 𝓟 I S.map x u) (mfderiv 𝓟 I S.map x v)
    rw [← h,← h,← hc]
    rfl) (EuclideanSpace.basisFun (Fin 2) ℝ) b
  rw [S.plane.volume_eq] at h
  rw [area,← hc,← Measure.map_map hi.continuous.measurable h.measurable,h.map_eq]

variable [SecondCountableTopology N]

theorem measurableEmbedding : MeasurableEmbedding S.map := by
  haveI := I.t1Space N
  exact S.measurable_map.measurableEmbedding S.embedding.injective

include S in
theorem measurable_surface : MeasurableSet P := by
  have h := S.measurableEmbedding.measurableSet_range
  rwa [S.range_eq] at h

/-- The area is carried by the surface, where its total mass is infinite. -/
theorem area_carrier : S.area Pᶜ = 0 ∧ S.area P = ⊤ := by
  have hP : S.map ⁻¹' P = univ := eq_univ_of_forall S.mem
  rw [area,S.measurableEmbedding.map_apply,S.measurableEmbedding.map_apply,preimage_compl,hP,
    compl_univ,measure_empty,S.plane.infinite]
  exact ⟨rfl,rfl⟩

/-- Extended Lebesgue norms in the chart. -/
theorem eLpNorm_area {F : Type*} [NormedAddCommGroup F] (f : N → F) (p : ℝ≥0∞) :
    eLpNorm f p S.area = eLpNorm (f ∘ S.map) p S.plane.μ :=
  S.measurableEmbedding.eLpNorm_map_measure

theorem memLp_area {F : Type*} [NormedAddCommGroup F] {f : N → F} {p : ℝ≥0∞} :
    MemLp f p S.area ↔ MemLp (f ∘ S.map) p S.plane.μ :=
  S.measurableEmbedding.memLp_map_measure_iff

/-- Null sets of the area are those of Lebesgue measure in the chart. -/
theorem ae_area {p : N → Prop} : (∀ᵐ q ∂S.area, p q) ↔ ∀ᵐ y : X, p (S.map y) :=
  S.measurableEmbedding.ae_map_iff.trans S.plane.ae_iff

end SurfaceChart
end Curvature.Optical.ShortNull
