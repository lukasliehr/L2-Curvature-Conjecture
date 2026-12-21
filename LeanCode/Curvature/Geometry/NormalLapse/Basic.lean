import Curvature.Geometry.EmbeddedClock
import Curvature.Geometry.Time.Basic
import Curvature.Geometry.NormalFoliation.Norm
import Curvature.Geometry.AtlasConnection
import Curvature.Measure.ChartDensity.Induced
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# A smooth normal product, including time faces

For `st:a30-smooth-trace:normal-lapse`, use the real coordinate restricted
to the given interval. In the spatial chart and the extended ambient chart
a smooth diffeomorphism has a smooth local representative with invertible
differential. Its values only represent the product on the allowed side.
The time velocity is the within-interval derivative of the actual curve.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

/-- A local open extension in a label chart and an ambient chart.
The derivative is the ordinary derivative of that extension. -/
structure Rep (I : ModelWithCorners ℝ E H) (J : Time.Domain) (X : ℝ × N → M)
    (χ : OpenPartialHomeomorph N V) (a : M) where
  D : Set (ℝ × V)
  f : ℝ × V → E
  isOpen : IsOpen D
  smooth : ContDiffOn ℝ ∞ f D
  maps : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ D → X (s,x) ∈ (extChartAt I a).source
  agrees : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ D →
    f (s,χ x) = extChartAt I a (X (s,x))
  invertible : ∀ z ∈ (J.carrier ×ˢ χ.target) ∩ D, (fderiv ℝ f z).IsInvertible

variable [FiniteDimensional ℝ E]

/-- The restriction to J is a homeomorphism onto the ambient manifold.
Chart representatives implement the smooth diffeomorphism condition of
(C1). The clock's orientation specifies the normal. No field equation
is part of this definition. -/
structure Product (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (X : ℝ × N → M) : Prop where
  dimension : finrank ℝ E = 4
  spatial : finrank ℝ V = 3
  metric : IsLorentzian I g
  atlas : HasChartExtensions I I (id : M → M)
  clock : SmoothScalar I t
  timelike : ∀ p, clockSquare I g t p < 0
  embedding : Topology.IsEmbedding (fun q : J × N => X (q.1,q.2))
  onto : Function.Surjective (fun q : J × N => X (q.1,q.2))
  level : ∀ s ∈ J.carrier, ∀ x, t (X (s,x)) = s
  chart : ∀ χ ∈ maximalAtlas S ∞ N, ∀ s ∈ J.carrier, ∀ x ∈ χ.source,
    ∀ a, X (s,x) ∈ (extChartAt I a).source → ∃ R : Rep I J X χ a, (s,χ x) ∈ R.D
  velocity : ∀ s ∈ J.carrier, ∀ x a, X (s,x) ∈ (extChartAt I a).source →
    HasDerivWithinAt (fun r => extChartAt I a (X (r,x)))
      (chartD I a (X (s,x)) (normalVelocity I g t (X (s,x)))) J.carrier s

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

def leaf (X : ℝ × N → M) (s : ℝ) (x : N) := X (s,x)

namespace Product
variable (P : Product (V := V) I g J t X)
include P

theorem leaf_embedding (hs : s ∈ J.carrier) : Topology.IsEmbedding (leaf X s) :=
  P.embedding.comp (Topology.IsEmbedding.of_comp
    ((continuous_const (y := (⟨s,hs⟩ : J))).prodMk continuous_id) continuous_snd
    Topology.IsEmbedding.id)

theorem values (p : M) : t p ∈ J.carrier := by
  obtain ⟨⟨s,x⟩,rfl⟩ := P.onto p
  rw [P.level s s.property x]
  exact s.property

theorem levels (s : J) : range (leaf X s) = {p | t p = (s:ℝ)} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact P.level s s.property x
  · intro hp
    obtain ⟨⟨r,x⟩,rfl⟩ := P.onto p
    have he : (r:ℝ) = s := (P.level r r.property x).symm.trans hp
    exact ⟨x,by rw [← he]; rfl⟩

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]

theorem leaf_smooth (hs : s ∈ J.carrier) : ContMDiff S I ∞ (leaf X s) := by
  intro x
  let χ := chartAt V x
  let a := X (s,x)
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨R,hr⟩ := P.chart χ hc s hs x hx a (mem_extChartAt_source _)
  rw [contMDiffAt_iff_of_mem_source (mem_chart_source V x) (mem_chart_source H (leaf X s x))]
  refine ⟨(P.leaf_embedding hs).continuous.continuousAt,ContDiffAt.contDiffWithinAt ?_⟩
  have hd : ContDiffAt ℝ ∞ (fun y => R.f (s,y)) (χ x) :=
    (R.smooth.contDiffAt (R.isOpen.mem_nhds hr)).comp (χ x) (contDiffAt_const.prodMk contDiffAt_id)
  apply hd.congr_of_eventuallyEq
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (R.isOpen.mem_nhds hr)] with y hy hu
  have hh := R.agrees s hs (χ.symm y) (χ.map_target hy) (by rwa [χ.right_inv hy])
  rw [χ.right_inv hy] at hh
  exact hh.symm

end Product
end Curvature.NormalLapse
