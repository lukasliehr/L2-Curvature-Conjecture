import Curvature.Registration.MatchedData.Bounds

/-!
# Matched physical and reference cap data

Definition 32.15 (`st:fm034-2:matched-data`). The open cap map
acts between the original full zero fibres, with both normals future
directed. The physical clock increases in real time for both signs.
The actual lapse, label metric, and two second forms are retained.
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

structure MatchedData {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    (p : CapParameters) (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ) (F : ℝ × N → M)
    (γ : BilinearField S N) (I' : ModelWithCorners ℝ E' H') [IsManifold I' ∞ M']
    (g' : BilinearField I' M') (J' : Time.Domain) (τ : M' → ℝ)
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)] where
  physical : Physical I g J t F p.lower p.upper γ
  smooth : physical.Smooth
  vacuum : physical.Vacuum
  maximal : ∀ a : J, ∀ x : Leaf J t a, Initial.trace (physical.slice_riemannian a)
    (physical.second a) x = 0
  lapse_le : ∀ x, lapse I g t x ≤ 1
  physical_bound : physical.kL4Sup + physical.logSup ≤ ENNReal.ofReal p.κ
  reference : CapReference p I' g' J' τ
  reference_bound : reference.Bounded
  c : J
  c' : J'
  zero : c.val = 0
  zero' : c'.val = 0
  ψ : OpenPartialHomeomorph (Leaf J t c) (Leaf J' τ c')
  ψ_smooth : ContMDiffOn S S ∞ ψ ψ.source
  ψ_inverse : ContMDiffOn S S ∞ ψ.symm ψ.target
  first : ∀ x ∈ ψ.source,
    inducedField S S ψ (inducedField S I' (inclusion J' τ c') g') x =
      inducedField S I (inclusion J t c) g x
  second : ∀ x ∈ ψ.source,
    inducedField S S ψ (reference.k c') x = physical.second c x
  covers : ∀ x ∈ closedBall (0:X) (p.R₀+p.θ), ∃ q ∈ ψ.target,
    q.val = reference.y.invFun (Einstein.point 0 x)

namespace MatchedData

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

theorem bounded :
    d.reference.qLp 2 + d.reference.qLp 6 + d.reference.wLp + d.reference.logSup ≤
      ENNReal.ofReal (p.M * p.η) := d.reference_bound

/-- The open cap restriction used in the terminal registration. -/
def capCoordinates (x : Leaf J t d.c) : Target := d.reference.y.toFun (d.ψ x).val

def U : Set (Leaf J t d.c) :=
  {x | x ∈ d.ψ.source ∧ (d.ψ x).val ∈ d.reference.y.source ∧
    ‖Einstein.spacePart (d.capCoordinates x)‖ < p.R₀+p.θ}

def K (r : ℝ) : Set (Leaf J t d.c) :=
  {x | x ∈ d.ψ.source ∧ (d.ψ x).val ∈ d.reference.y.source ∧
    ‖Einstein.spacePart (d.capCoordinates x)‖ ≤ r}

theorem cap_time {x : Leaf J t d.c} (hx : (d.ψ x).val ∈ d.reference.y.source) :
    d.capCoordinates x 0 = 0 :=
  (d.reference.time _ hx).trans ((d.ψ x).property.trans d.zero')

theorem K_subset_U {r : ℝ} (hr : r < p.R₀+p.θ) : d.K r ⊆ d.U :=
  fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans_lt hr⟩

theorem K_mono {r s : ℝ} (hrs : r ≤ s) : d.K r ⊆ d.K s :=
  fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans hrs⟩

theorem cap_injective {r : ℝ} : InjOn d.capCoordinates (d.K r) := by
  intro x hx y hy he
  exact d.ψ.injOn hx.1 hy.1 (Subtype.ext (d.reference.y.injOn hx.2.1 hy.2.1 he))

theorem cap_target {x : X} (hx : x ∈ closedBall (0:X) (p.R₀+p.θ)) :
    ∃ q ∈ d.ψ.source, (d.ψ q).val ∈ d.reference.y.source ∧
      d.capCoordinates q = Einstein.point 0 x := by
  obtain ⟨q,hq,he⟩ := d.covers x hx
  have hh := d.reference.contains (p.cap_mem le_rfl (x := x) (by simpa using hx))
  refine ⟨d.ψ.symm q,d.ψ.map_target hq,?_,?_⟩
  · rw [d.ψ.right_inv hq,he]
    exact d.reference.y.map_target' hh
  · rw [capCoordinates,d.ψ.right_inv hq,he,d.reference.y.right_inv' hh]

end MatchedData
end Curvature.Registration
