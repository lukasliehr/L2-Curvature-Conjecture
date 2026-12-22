import Curvature.Geometry.GlobalChart.Tensors
import Curvature.Geometry.IsometricPullbacks

/-!
# Tensor norms and distance in a global chart

Part 16, `st:fd154-1:chart-comparison`. The chart is an isometry onto `ℝ³` with the
coordinate metric. The volume, the extended tensor norms and the length distance are
therefore the Cartesian ones. Measurability with respect to the completed measures is
that of the component array. It is the same on both sides since the null sets agree.
-/

open Filter MeasureTheory Set Module Manifold Matrix
open scoped ENNReal ContDiff Manifold Matrix Real Topology
noncomputable section

namespace Curvature.GlobalChart

open MetricWeights (Comparable weight matrix)
open IsometricPullback (pull)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (hg : IsRiemannian I g)
    {r s : ℕ} {Q : ℝ}

section Distance

omit [IsManifold I ∞ M] in
include z in
theorem hausdorff : T2Space M := z.toHomeomorph.isEmbedding.t2Space

omit [IsManifold I ∞ M] in
include z in
theorem connected : ConnectedSpace M := z.toHomeomorph.symm.surjective.connectedSpace
  z.toHomeomorph.symm.continuous

theorem lengthComplete (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) : hg.LengthComplete :=
  (IsometricPullback.complete_iff z.symm (riemannian z hg) hg rfl).mp
    (ComparableCoordinates.complete (riemannian z hg) hQ h).2.2.2.2

theorem dist_chart [T2Space M] [PreconnectedSpace M] (p q : M) :
    hg.dist p q = (riemannian z hg).dist (z p) (z q) := by
  rw [IsometricPullback.dist z.symm (riemannian z hg) hg rfl, z.symm_apply_apply,
    z.symm_apply_apply]

theorem dist_bounds [T2Space M] [PreconnectedSpace M] (hQ : 1 ≤ Q)
    (h : Comparable (metric g z) Q) (p q : M) :
    √(Q⁻¹) * ‖z p - z q‖ ≤ hg.dist p q ∧ hg.dist p q ≤ √Q * ‖z p - z q‖ := by
  rw [dist_chart z hg]
  exact (ComparableCoordinates.complete (riemannian z hg) hQ h).1 _ _

theorem complete [T2Space M] [PreconnectedSpace M] (hQ : 1 ≤ Q)
    (h : Comparable (metric g z) Q) :
    hg.SequentiallyComplete ∧ @CompleteSpace M hg.metric.toUniformSpace := by
  have hs := hg.lengthComplete_iff.mp (lengthComplete z hg hQ h)
  refine ⟨hs, ?_⟩
  letI : MetricSpace M := hg.metric
  exact @Metric.complete_of_cauchySeq_tendsto M hg.metric.toPseudoMetricSpace fun u hu =>
    hs u ((@Metric.cauchySeq_iff M ℕ hg.metric.toPseudoMetricSpace _ _ u).mp hu)

end Distance

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Completed measurability of a tensor field, tested on its coordinate array. -/
def MeasurableField (F : Tensor.Field X M r s) : Prop :=
  AEStronglyMeasurable (array z F) (hg.volumeMeasure b₃)

/-- Membership in `Lᵖ` for the metric length and the metric volume. -/
def Mem (F : Tensor.Field X M r s) (p : ℝ≥0∞) : Prop :=
  MeasurableField z hg F ∧ eLpNorm (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) < ⊤

theorem measurable_iff (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q)
    (F : Tensor.Field X M r s) :
    MeasurableField z hg F ↔ AEStronglyMeasurable (fun y => array z F (z.symm y)) volume := by
  have hs := (riemannian z hg).symm
  have hm : MeasurableEmbedding z := z.toHomeomorph.measurableEmbedding
  have he : (fun y => array z F (z.symm y)) ∘ z = array z F :=
    funext fun x => congrArg (array z F) (z.symm_apply_apply x)
  have hk := hm.aestronglyMeasurable_map_iff (g := fun y => array z F (z.symm y))
    (μ := hg.volumeMeasure b₃)
  rw [he, volume_map z hg] at hk
  exact hk.symm.trans ⟨fun hF => hF.mono_ac (Measure.absolutelyContinuous_of_le_smul
      (CoordinateDensity.volume_le hs hQ h)), fun hF => hF.mono_ac
      (Measure.absolutelyContinuous_of_le_smul (CoordinateDensity.measure_le hs hQ h))⟩

/-- The two memberships agree, including at `p = ∞`. -/
theorem mem_iff (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) (F : Tensor.Field X M r s)
    (p : ℝ≥0∞) : Mem z hg F p ↔ MemLp (fun y => array z F (z.symm y)) p volume := by
  have he := eLpNorm_bounds z hg hQ h F p
  exact and_congr (measurable_iff z hg hQ h F)
    ⟨fun hF => he.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF),
      fun hF => he.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF)⟩

/-- The metric length of a completed-measurable field is completed measurable. A Borel
version of the finite array gives a Borel version of the length. -/
theorem measurable_length {F : Tensor.Field X M r s} (hF : MeasurableField z hg F) :
    AEStronglyMeasurable (fun x => hg.tensorNorm (F x)) (hg.volumeMeasure b₃) := by
  let A := hF.mk
  let G (y : X) : Tensor X r s := (Tensor.components (b₃).toBasis r s).symm (A (z.symm y)).ofLp
  have hB : MetricWeights.Borel (fun y (_ : Unit) => G y) := fun _ k => by
    simp only [G, LinearEquiv.apply_symm_apply]
    exact ((EuclideanSpace.proj k).continuous.measurable.comp
      hF.stronglyMeasurable_mk.measurable).comp z.symm.continuous.measurable
  have hm := (MetricWeights.measurable_length (riemannian z hg) hB).comp z.continuous.measurable
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hF.ae_eq_mk] with x hx
  have hp : G (z x) = pull z.symm F (z x) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    have h := congrArg WithLp.ofLp (array_symm z F (z x))
    rw [z.symm_apply_apply] at h
    exact (congrArg (fun y => (A y).ofLp) (z.symm_apply_apply x)).trans
      ((congrArg WithLp.ofLp hx.symm).trans h)
  change MetricWeights.length (riemannian z hg) (z x) (fun _ : Unit => G (z x)) = _
  rw [hp, (length_pull z hg F (z x)).1]
  exact congrArg (fun p => hg.tensorNorm (F p)) (z.symm_apply_apply x)

theorem memLp_iff (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) {F : Tensor.Field X M r s}
    (hF : MeasurableField z hg F) (p : ℝ≥0∞) :
    MemLp (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) ↔
      MemLp (fun y => array z F (z.symm y)) p volume :=
  Iff.trans ⟨fun hp => ⟨hF, hp.2⟩, fun hp => ⟨measurable_length z hg hF, hp.2⟩⟩
    (mem_iff z hg hQ h F p)

/-- All conclusions for a global chart with `Q⁻¹ δ ≤ g ≤ Q δ`. The exponent is arbitrary,
with `3/(2p) = 0` at `p = ∞`, and the two norm bounds include infinite norms. -/
theorem chart_comparison (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) :
    (hg.volumeMeasure b₃).map z =
      volume.withDensity (fun y => ENNReal.ofReal (weight (metric g z) y)) ∧
    (∀ y, Q ^ (-(3:ℝ)/2) ≤ weight (metric g z) y ∧ weight (metric g z) y ≤ Q ^ (3/2:ℝ)) ∧
    (∀ y ξ : X, let q := weight (metric g z) y • (matrix (metric g z) y)⁻¹
      Q ^ (-(5:ℝ)/2) * ‖ξ‖^2 ≤ ξ.ofLp ⬝ᵥ q *ᵥ ξ.ofLp ∧
        ξ.ofLp ⬝ᵥ q *ᵥ ξ.ofLp ≤ Q ^ (5/2:ℝ) * ‖ξ‖^2) ∧
    (∀ (r s : ℕ) (F : Tensor.Field X M r s) (p : ℝ≥0∞), MeasurableField z hg F →
      let P := Q ^ ((↑(r+s) : ℝ)/2 + 3/(2*p.toReal))
      (MemLp (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) ↔
        MemLp (fun y => array z F (z.symm y)) p volume) ∧
      eLpNorm (fun y => array z F (z.symm y)) p volume ≤
        ENNReal.ofReal P * eLpNorm (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) ∧
      eLpNorm (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) ≤
        ENNReal.ofReal P * eLpNorm (fun y => array z F (z.symm y)) p volume) ∧
    ∃ (_ : T2Space M) (_ : ConnectedSpace M), hg.LengthComplete ∧ hg.SequentiallyComplete ∧
      @CompleteSpace M hg.metric.toUniformSpace ∧
      ∀ p q, √(Q⁻¹) * ‖z p - z q‖ ≤ hg.dist p q ∧ hg.dist p q ≤ √Q * ‖z p - z q‖ := by
  letI := hausdorff z
  letI := connected z
  obtain ⟨hs, hc⟩ := complete z hg hQ h
  exact ⟨volume_map z hg, fun y => (matrix_bounds z hg hQ h y).1, flux_bounds z hg hQ h,
    fun r s F p hF => ⟨memLp_iff z hg hQ h hF p, eLpNorm_bounds z hg hQ h F p⟩,
    inferInstance, inferInstance, lengthComplete z hg hQ h, hs, hc, dist_bounds z hg hQ h⟩

end Curvature.GlobalChart
