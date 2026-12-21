import Curvature.Registration.TerminalSetting
import Curvature.Registration.GraphMetric

/-!
# Agreement of the two observers on the original side

For st:fd034-2:terminal-start and st:fd034-2:branch-local the
observer is identified by its length, orientation and orthogonality.
The argument holds on the entire common past side of the extension.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace MatchedData

variable (L : d.Extension) {y : M'} {z : Target}

theorem model_domain {z : Target} (hz : z ∈ L.V) : z ∈ (d.model L).V := by
  rw [model,L.reference_target]
  exact hz

theorem model_metric (hy : y ∈ d.reference.y.source)
    (hz : d.reference.y.toFun y ∈ L.V) (ht : d.reference.y.toFun y 0 ≤ 0)
    (v w : TangentSpace I' y) :
    (d.model L).G (d.reference.y.toFun y)
      (mvfderiv I' d.reference.y.toFun y v) (mvfderiv I' d.reference.y.toFun y w) =
        g' y v w := by
  rw [model,L.reference_past _ (show d.reference.y.toFun y ∈ _ from ⟨hz,ht⟩),
    d.reference.coord_metric hy]

theorem model_normal (hy : y ∈ d.reference.y.source)
    (hz : d.reference.y.toFun y ∈ L.V) (ht : d.reference.y.toFun y 0 ≤ 0) :
    mvfderiv I' d.reference.y.toFun y (normal I' g' τ y) =
      (d.model L).ν (d.reference.y.toFun y) := by
  have H := d.model_metric L hy hz ht
  have hu := (H (normal I' g' τ y) (normal I' g' τ y)).trans
    (normal_unit (d.reference.timelike y))
  apply (d.model L).ν_unique (d.model_domain L hz) hu
  · rw [(d.model L).future_iff_time_pos (d.model_domain L hz),hu,d.reference.coord_time hy]
    refine ⟨neg_one_lt_zero,?_⟩
    have hh := d.reference.flat_normal y (normal I' g' τ y)
    rw [normal_unit (d.reference.timelike y),neg_mul,neg_inj] at hh
    exact (mul_pos_iff_of_pos_left (lapse_pos (d.reference.timelike y))).mp
      (hh ▸ zero_lt_one)
  · intro w hw
    obtain ⟨v,rfl⟩ := (d.reference.coords_invertible hy).surjective w
    rw [d.reference.coord_time hy] at hw
    rw [H,d.reference.flat_normal,hw,mul_zero]

theorem model_future (hy : y ∈ d.reference.y.source)
    (hz : d.reference.y.toFun y ∈ L.V) (ht : d.reference.y.toFun y 0 ≤ 0)
    (v : TangentSpace I' y) :
    (d.model L).Future (d.reference.y.toFun y) (mvfderiv I' d.reference.y.toFun y v) ↔
      d.reference.orientation.future y v := by
  have hn := normal_future_oriented d.reference.orientation d.reference.timelike d.reference.past y
  rw [(d.model L).future_iff (d.model_domain L hz),← d.model_normal L hy hz ht,
    d.model_metric L hy hz ht,d.model_metric L hy hz ht,
    DivCurl.TimeOrientation.future_iff_reference d.reference.metric hn]
  rfl

theorem model_future_iff (hz : z ∈ L.V) (ht : z 0 ≤ 0) (v : Target) :
    (d.model L).Future z v ↔
      d.reference.orientation.future (d.reference.y.invFun z) (capParamD I' d.reference.y z v) := by
  have h := L.domain (show z ∈ _ from ⟨hz,ht⟩)
  have he := d.reference.y.right_inv' h
  have H := d.model_future L (d.reference.y.map_target' h) (by rwa [he]) (by rwa [he])
    (capParamD I' d.reference.y z v)
  rwa [d.reference.coord_within h,he] at H

end MatchedData
end Curvature.Registration
