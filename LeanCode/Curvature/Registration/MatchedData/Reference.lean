import Curvature.Registration.MatchedData.Basic
import Curvature.Registration.TiltedK.Regular.Field
import Curvature.Registration.ReferenceExtension.Basic
import Curvature.Geometry.MaximalSlab.Basic

/-!
# The original reference solution for a signed cap

Definition 32.15(2)–(3) (`st:fm034-2:matched-data`). The reference
clock, spacetime, full leaves, and the relative chart are all part of
the original solution. The coordinate metric is the actual pullback
on the given side. The open extension will be separate data.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

section Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (y : PartialEquiv M Target)

/-- The chart's inverse differential, including the derivative at the cap. -/
def capParamD (z : Target) : Target →L[ℝ] TangentSpace I (y.invFun z) :=
  mfderivWithin D₄ I y.invFun y.target z

def capMetric (z : Target) : Chart.Form Target :=
  pullForm (capParamD I y z) (g (y.invFun z))

end Coordinates

structure CapReference {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    (p : CapParameters) (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (g : BilinearField I M) (J : Time.Domain) (τ : M → ℝ)
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)] where
  dimension : finrank ℝ E = 4
  atlas : HasChartExtensions I I (id : M → M)
  metric : IsLorentzian I g
  orientation : DivCurl.TimeOrientation I g
  vacuum : metric.Vacuum
  clock : SmoothScalar I τ
  interval : J.carrier = p.unit
  onto : range τ = J.carrier
  timelike : ∀ q, clockSquare I g τ q < 0
  past : ∀ q, orientation.future q (-gradient I g τ q)
  boundary : ∀ q, τ q = 0 → I.IsBoundaryPoint q
  leaf : ∀ a : J, ContMDiff S I ∞ (inclusion J τ a)
  spatial : ∀ a : J, IsRiemannian S (inducedField S I (inclusion J τ a) g)
  maximal : ∀ a : J, ∀ x : Leaf J τ a, Initial.trace (spatial a)
    (Hypersurface.secondForm S I metric.toSmoothMetric (inclusion J τ a)
      (fun z => normal I g τ z.val)) x = 0
  lapse_bounds : ∀ q, lapse I g τ q ∈ Icc (1/2) 1
  y : PartialEquiv M Target
  source_open : IsOpen y.source
  target_relative : ∃ U, IsOpen U ∧ y.target = U ∩ p.side
  smooth : ContMDiffOn I D₄ ∞ y.toFun y.source
  inverse_smooth : ContMDiffOn D₄ I ∞ y.invFun y.target
  /-- The chart germs up to the face, in the local extension convention (C1). -/
  forward : ∀ q ∈ y.source, ∀ a, q ∈ (extChartAt I a).source →
    ∃ f W, ChartRepresentative I D₄ y.toFun a (y.toFun q) q f W
  /-- The inverse is only prescribed on the given side. Its local
  Euclidean representative is smooth on an open neighbourhood. -/
  inverse : ∀ z ∈ y.target, ∀ a, y.invFun z ∈ (extChartAt I a).source →
    ∃ (f : Target → E) (W : Set Target), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
      ∀ z' ∈ y.target, z' ∈ W → y.invFun z' ∈ (extChartAt I a).source ∧
        f z' = extChartAt I a (y.invFun z')
  time : ∀ q ∈ y.source, y.toFun q 0 = τ q
  germs : ∀ z ∈ y.target, z 0 = 0 → Coarea.ExtendsAt ∞ y.target z (capMetric I g y)
  contains : p.Q ⊆ y.target
  compare : ∀ z ∈ p.Q, ∀ v : X, p.M⁻¹ * ‖v‖ ^ 2 ≤
    capMetric I g y z (Einstein.point 0 v) (Einstein.point 0 v) ∧
    capMetric I g y z (Einstein.point 0 v) (Einstein.point 0 v) ≤ p.M * ‖v‖ ^ 2
  time_column : ∀ z ∈ p.Q, capParamD I y z (axis 0) =
    lapse I g τ (y.invFun z) • normal I g τ (y.invFun z)
  speed : ∀ q ∈ y.source, y.toFun q ∈ p.Q → ∀ v : TangentSpace I q,
    Causal.Future I g (normal I g τ) q v →
    ‖mvfderiv I (Einstein.spacePart ∘ y.toFun) q v‖ ≤ p.C₀ * mvfderiv I τ q v

namespace CapReference
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

abbrev G := capMetric I g R.y
abbrev k (a : J) : BilinearField S (Leaf J τ a) :=
  Hypersurface.secondForm S I R.metric.toSmoothMetric (inclusion J τ a)
    (fun z => normal I g τ z.val)

def q (x : M) := R.metric.observerNorm (normal_unit (R.timelike x))
  (extendedSecondField I R.metric τ x)

theorem inverse_time {z : Target} (hz : z ∈ R.y.target) : τ (R.y.invFun z) = z 0 := by
  rw [← R.time _ (R.y.map_target' hz),R.y.right_inv' hz]

theorem target_unique : UniqueDiffOn ℝ R.y.target := by
  obtain ⟨U,hu,hU⟩ := R.target_relative
  rw [hU,inter_comm]
  apply UniqueDiffOn.inter _ hu
  let L : Target →L[ℝ] ℝ := p.σ • EuclideanSpace.proj 0
  have hc : Convex ℝ p.side := convex_halfSpace_ge L.toLinearMap.isLinear 0
  apply uniqueDiffOn_convex hc
  refine ⟨Einstein.point p.σ 0,interior_maximal (show {z | 0 < L z} ⊆ p.side from
    fun z hz => (show 0 < L z from hz).le) (isOpen_lt continuous_const L.continuous) ?_⟩
  change 0 < p.σ * p.σ
  rcases p.sign with h|h <;> rw [h] <;> norm_num

theorem G_apply (z v w : Target) :
    R.G z v w = g (R.y.invFun z) (capParamD I R.y z v) (capParamD I R.y z w) := rfl

theorem G_symm (z v w : Target) : R.G z v w = R.G z w v := R.metric.symm _ _ _

theorem time_norm {z : Target} (hz : z ∈ p.Q) :
    R.G z (axis 0) (axis 0) = -(lapse I g τ (R.y.invFun z) ^ 2) := by
  rw [R.G_apply,R.time_column z hz,map_smul (g _),smul_apply,map_smul,
    normal_unit (R.timelike _),smul_eq_mul,smul_eq_mul]
  ring

theorem time_negative {z : Target} (hz : z ∈ p.Q) : R.G z (axis 0) (axis 0) < 0 := by
  rw [R.time_norm hz]
  exact neg_lt_zero.mpr (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (R.lapse_bounds _).1))

theorem spatial_positive {z : Target} (hz : z ∈ p.Q) {w : Target} (ht : w 0 = 0) (hw : w ≠ 0) :
    0 < R.G z w w := by
  have he : Einstein.point 0 (Einstein.spacePart w) = w := by
    simpa only [ht] using Einstein.point_spacePart w
  have hn : Einstein.spacePart w ≠ 0 := fun h =>
    hw (he.symm.trans ((congrArg (Einstein.point 0) h).trans Einstein.spacetime.map_zero))
  have h := (R.compare z hz (Einstein.spacePart w)).1
  rw [he] at h
  exact (mul_pos (inv_pos.mpr (zero_lt_one.trans_le p.one_le))
    (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le h

end CapReference
end Curvature.Registration
