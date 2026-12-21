import Curvature.Weighted.Elliptic.Geometry
import Curvature.Hilbert.ManifoldEnergy.Measure

/-!
# Borel volume classes on coordinate patches

For `st:weighted-elliptic-b:AE-class`, real fields are measured in
arbitrary smooth coordinates. All transfers use equivalence of null
sets, including the pullback of a completed measurable class.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
variable [MeasurableSpace M] [BorelSpace M]
    {a b s : ℕ} {u v : M → ℝ} {T S : Tensor.Field X M a b}

section Transfer

local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

variable (hg : IsRiemannian I g) {c : OpenPartialHomeomorph M X}
    (hc : c ∈ maximalAtlas I ∞ M) {E : Type*} [NormedAddCommGroup E] {f : M → E}

omit [ConnectedSpace M] [T2Space M] in
include hc in
theorem chart_ae {P : M → Prop} :
    (∀ᵐ p ∂(Harmonic.volumeMeasure hg).restrict c.source, P p) ↔
      ∀ᵐ y ∂volume.restrict c.target, P (c.symm y) :=
  Hilbert.ManifoldEnergy.ae_chart_iff hg hc

omit [ConnectedSpace M] [T2Space M] in
include hc in
theorem chart_measurable_iff :
    AEStronglyMeasurable f ((Harmonic.volumeMeasure hg).restrict c.source) ↔
      AEStronglyMeasurable (f ∘ c.symm) (volume.restrict c.target) := by
  obtain ⟨hl,hr⟩ := Coarea.chart_volume_ac e hg hc
  change AEStronglyMeasurable f ((hg.volumeMeasure e).restrict c.source) ↔ _
  constructor
  · intro hm
    rw [← Coarea.map_chart_symm e hg hc] at hm
    exact (hm.comp_aemeasurable (Coarea.chart_symm_aemeasurable e hg hc)).mono_ac hr
  intro hm
  have hh := hm.mono_ac hl
  rw [← Coarea.map_chart_volume e hg hc] at hh
  refine (hh.comp_aemeasurable (c.continuousOn.aemeasurable
    c.open_source.measurableSet)).congr ?_
  filter_upwards [ae_restrict_mem c.open_source.measurableSet] with p hp
  simp only [Function.comp_apply,c.left_inv hp]

omit [ConnectedSpace M] [T2Space M] in
include hc in
theorem chart_measurable (hu : AEStronglyMeasurable f (Harmonic.volumeMeasure hg)) :
    AEStronglyMeasurable (f ∘ c.symm) (volume.restrict c.target) :=
  (chart_measurable_iff hg hc).mp hu.restrict

omit [ConnectedSpace M] [T2Space M] in
theorem measurable_of_charts (h : ∀ c ∈ maximalAtlas I ∞ M,
    AEStronglyMeasurable (f ∘ c.symm) (volume.restrict c.target)) :
    AEStronglyMeasurable f (Harmonic.volumeMeasure hg) := by
  let S := fun p : M => (chartAt X p).source
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable S (fun p => (chartAt X p).open_source)
  have hc : ⋃ p, S p = univ := iUnion_eq_univ_iff.mpr fun p => ⟨p,mem_chart_source X p⟩
  have ht' : ⋃ p : t, S p.val = univ := by
    rw [← biUnion_eq_iUnion t (fun p _ => S p),he,hc]
  letI : Countable t := ht.to_subtype
  have hp (p : t) : AEStronglyMeasurable f ((Harmonic.volumeMeasure hg).restrict (S p.val)) :=
    (chart_measurable_iff hg (chart_mem_maximalAtlas p.val)).mpr
      (h _ (chart_mem_maximalAtlas p.val))
  have hm := AEStronglyMeasurable.iUnion hp
  rwa [ht',Measure.restrict_univ] at hm

end Transfer

omit [ConnectedSpace M] [T2Space M] in
theorem LocalScalar.measurable (hu : LocalScalar s u) (hg : IsRiemannian I g) :
    AEStronglyMeasurable u (Harmonic.volumeMeasure hg) :=
  measurable_of_charts hg fun c hc => (hu c hc).localL2.aestronglyMeasurable

omit [ConnectedSpace M] [T2Space M] in
theorem LocalScalar.congr (hu : LocalScalar s u) (he : u =ᵐ[Harmonic.volumeMeasure hg] v) :
    LocalScalar s v := fun c hc =>
  (hu c hc).congr ((chart_ae hg hc).mp (ae_restrict_of_ae he))

omit [ConnectedSpace M] [T2Space M] in
theorem components_congr {c : OpenPartialHomeomorph M X} (hc : c ∈ maximalAtlas I ∞ M)
    (he : ∀ᵐ p ∂Harmonic.volumeMeasure hg, T p = S p) :
    components c T =ᵐ[volume.restrict c.target] components c S := by
  filter_upwards [(chart_ae hg hc).mp (ae_restrict_of_ae he)] with x hx
  refine PiLp.ext fun i => ?_
  change Tensor.inChart Initial.basis c T i.1 i.2 x =
    Tensor.inChart Initial.basis c S i.1 i.2 x
  unfold Tensor.inChart
  rw [hx]

omit [ConnectedSpace M] [T2Space M] in
theorem LocalTensor.congr (ht : LocalTensor s T)
    (he : ∀ᵐ p ∂Harmonic.volumeMeasure hg, T p = S p) :
    LocalTensor s S :=
  fun c hc => (ht c hc).congr (components_congr hc he)

namespace CoreAtlas

variable (A : CoreAtlas M) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace M] [BorelSpace M] in
theorem piece_congr (q : A.Index) {v w : X → E}
    (h : v =ᵐ[volume.restrict (A.chart q).target] w) :
    A.piece q v =ᵐ[volume] A.piece q w := by
  filter_upwards [(ae_restrict_iff' (A.chart q).open_target.measurableSet).mp h] with x hx
  by_cases hm : x ∈ (A.chart q).target
  · rw [piece,piece,indicator_of_mem hm,indicator_of_mem hm,hx hm]
  · rw [piece,piece,indicator_of_notMem hm,indicator_of_notMem hm]

theorem scalarPiece_congr (q : A.Index) (h : u =ᵐ[Harmonic.volumeMeasure hg] v) :
    A.scalarPiece u q =ᵐ[volume] A.scalarPiece v q :=
  A.piece_congr q ((chart_ae hg (A.atlas q)).mp (ae_restrict_of_ae h))

theorem tensorPiece_congr (q : A.Index) (h : ∀ᵐ p ∂Harmonic.volumeMeasure hg, T p = S p) :
    A.tensorPiece T q =ᵐ[volume] A.tensorPiece S q :=
  A.piece_congr q (components_congr (A.atlas q) h)

end CoreAtlas
end Curvature.Weighted.Elliptic
