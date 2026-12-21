import Curvature.Registration.TerminalSetting.Construction.Cap
import Curvature.Geometry.EmbeddedClock

/-!
# The two induced forms in the forward clock

Lemma 32.18 (`st:fd034-2:terminal-start`). The inclusion of the
actual zero leaf is unchanged by the time shift. For the second form
use the ambient normal, which is the same on the whole slab.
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

namespace MatchedData

private theorem physical_second {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M]
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {a b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ) (hs : h.Smooth) (s : J) (q : Leaf J t s)
    (u v : TangentSpace S q) :
    h.second s q u v = h.space.slab.metric.toSmoothMetric.secondForm t q.val
      (mfderiv S I (inclusion J t s) q u) (mfderiv S I (inclusion J t s) q v) :=
  h.space.slab.metric.level_secondForm hs.1.clock h.space.slab.timelike
    ((h.space.slab.smooth s).mdifferentiable (by simp) q) u v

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

attribute [local instance] Change.charts Change.manifold

theorem original_tangent (q : d.TopLeaf) (v : TangentSpace S q) :
    mfderiv S I (inclusion J t d.c) (d.original q) (mfderiv S S d.original q v) =
      mfderiv S I (inclusion d.physical.forward.toDomain
        (d.physical.shift.clock t) d.forwardCap) q v :=
  (mfderiv_comp_apply q ((d.physical.space.slab.smooth d.c).mdifferentiable
    (by simp) (d.original q)) (d.original_smooth.mdifferentiable (by simp) q) v).symm

theorem translated_first (q : d.TopLeaf) :
    inducedField S S d.original (inducedField S I (inclusion J t d.c) g) q =
      inducedField S I (inclusion d.physical.forward.toDomain
        (d.physical.shift.clock t) d.forwardCap) g q := by
  ext u v
  rw [inducedField_apply,inducedField_apply,inducedField_apply,
    d.original_tangent,d.original_tangent]
  rfl

theorem translated_second (q : d.TopLeaf) :
    inducedField S S d.original (d.physical.second d.c) q =
      d.physical.translate.second d.forwardCap q := by
  have hn : normal I g (d.physical.shift.clock t) = normal I g t :=
    funext fun x => (d.physical.translate_clock x).2.2.2
  ext u v
  rw [inducedField_apply,physical_second d.physical d.smooth,
    physical_second d.physical.translate (d.physical.translate_smooth d.smooth),
    d.original_tangent,d.original_tangent,SmoothMetric.secondForm,SmoothMetric.secondForm,hn]
  rfl

end MatchedData
end Curvature.Registration
