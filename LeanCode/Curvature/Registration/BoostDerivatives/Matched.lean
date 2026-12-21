import Curvature.Registration.BoostDerivatives
import Curvature.Registration.MatchedData.Bounds

/-!
# The boost inequalities in the matched cap data

In `st:fm034-2:matched-data` the pointwise reference length is the
observer norm after extending the second form by zero. Identify it
with the intrinsic length, and specialize `st:fd034-2:boost-derivatives`
using the original physical and reference clocks.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {param : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {D : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {a b : ℝ} {γ : BilinearField S N} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ M']
    {h : BilinearField J M'} {D' : Time.Domain} {τ : M' → ℝ}
    [∀ s : D, ChartedSpace X (Leaf D t s)] [∀ s : D, IsManifold S ∞ (Leaf D t s)]
    [∀ s : D', ChartedSpace X (Leaf D' τ s)] [∀ s : D', IsManifold S ∞ (Leaf D' τ s)]

theorem CapReference.q_eq (R : CapReference param J h D' τ) {s : D'} (p : Leaf D' τ s) :
    R.q p.val = (R.spatial s).tensorNorm (Tensor.ofFormField (R.k s) p) :=
  Boost.observer_second_leaf R.metric R.dimension R.clock R.timelike
    ((R.leaf s).mdifferentiable (by simp) p) (fun q => q.property) (R.spatial s)

namespace Boost

theorem matched_derivatives (H₀ : Physical I g D t F a b γ)
    (R : CapReference param J h D' τ) (ht : SmoothScalar I t)
    {U : Set M} {Φ : M → M'} (hΦ : IsometryOn I J g h U Φ)
    {s : D} (p : Leaf D t s) (hp : p.val ∈ U)
    (hν : value I J g h t τ Φ p.val ∈ Icc 0 (5/4)) :
    let r : D' := ⟨τ (Φ p.val), R.onto ▸ mem_range_self _⟩
    let q : Leaf D' τ r := ⟨Φ p.val,rfl⟩
    let A := (H₀.slice_riemannian s).tensorNorm (capDlog I g D t s p)
    let A' := (R.spatial r).tensorNorm (capDlog J h D' τ r q)
    let k := (H₀.slice_riemannian s).tensorNorm (Tensor.ofFormField (H₀.second s) p)
    let ν := value I J g h t τ Φ
    |mvfderiv I ν p.val (normal I g t p.val)| ≤ 2 * (A + A' + R.q (Φ p.val)) ∧
    (H₀.slice_riemannian s).differentialNorm (ν ∘ inclusion D t s) p ≤
      2 * (k + A' + R.q (Φ p.val)) := by
  intro r q A A' k ν
  have he : R.q (Φ p.val) = _ := R.q_eq q
  rw [he]
  exact leaf_derivatives H₀.space.slab.metric R.metric H₀.space.slab.dimension R.dimension
    ht R.clock H₀.space.slab.timelike R.timelike
    ((H₀.space.slab.smooth s).mdifferentiable (by simp) p)
    ((R.leaf r).mdifferentiable (by simp) q)
    (fun z => z.property) (fun z => z.property) (H₀.slice_riemannian s) (R.spatial r)
    hΦ hp rfl hν

end Boost
end Curvature.Registration
