import Curvature.Introduction.Development.Shift.Assembly
import Curvature.Terminal.Carrier.Tensors

/-!
# Choice of spacetime carrier

Lemma 132.11 (`cont:copy`). The points of a second-countable Hausdorff
space are coded by sets of natural numbers. The range of the code lies in
the lowest universe, and its lift serves in every prescribed one. All fields
of a development are transported along this bijection.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

universe w

namespace Curvature.Terminal.Carrier

open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]

omit [ChartedSpace H M] in
/-- A set in every universe with the points of the spacetime. -/
theorem carrier (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ N : Type w, Nonempty (N ≃ M) := by
  obtain ⟨β,hβ⟩ := Harmonic.SmallCarrier.point_code M
  exact ⟨ULift.{w} (range β),⟨Equiv.ulift.trans (Equiv.ofInjective β hβ).symm⟩⟩

attribute [local instance] leafCharts leafManifold

section Transport

variable {D : MaximalData} {J : Time.Forward} {g : BilinearField I M} {t : M → ℝ}
    {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {N : Type*} (e : N ≃ M)

include d in
/-- The development on a given carrier. -/
theorem development :
    Development D I J (metric e g) (t ∘ back e) ((back e).symm ∘ ι) ((back e).symm ∘ F) := by
  let C := cutMap e d.space d.product
  let k := space e d.space
  let P := parametrization e d.space d.product
  refine ⟨k,?_,k.boundary_eq,fun τ hτ => ?_,fun τ => ?_,fun τ p => ?_,fun τ ε hε => ?_,P,
    fun x => congrArg (back e).symm (d.initial x),?_,?_⟩
  · exact vacuum e d.space.slab.metric d.space.atlas _ d.vacuum
  · exact cauchy e d.space.slab.metric d.space.atlas d.space.slab.clock (d.cauchy τ hτ)
  · exact (IsometricPullback.complete_iff (C.leaf τ) (k.slab.slice_metric τ)
      (d.space.slab.slice_metric _) (C.metric τ)).mpr (d.complete _)
  · exact (Initial.trace_pullback (C.leaf τ) _ _ (C.metric τ).symm (C.second τ).symm p).trans
      (d.maximal _ _)
  · obtain ⟨B,hB,hout⟩ := d.asymptotic τ ε hε
    refine ⟨leafDiffeo e τ ⁻¹' B,(leafDiffeo e τ).toHomeomorph.isCompact_preimage.mpr hB,
      fun p hp => ?_⟩
    rw [lapse_map e d.space.slab.metric d.space.atlas d.space.slab.clock]
    exact hout (leafDiffeo e τ p) hp
  · exact (label_metric e d.product P ⟨0,J.zero⟩).trans d.initial_metric
  · exact (label_second e d.space d.product ⟨0,J.zero⟩).trans d.initial_second

theorem smooth (hd : d.Smooth) : (development d e).Smooth :=
  SmoothScalar.comp hd (extensions e d.space.atlas)

theorem admissible (hd : d.Admissible) : (development d e).Admissible :=
  (cutMap e d.space d.product).admissible hd

end Transport

variable {D : MaximalData} {J : Time.Forward} {g : BilinearField I M} {t : M → ℝ}
    {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]

/-- Lemma `cont:copy`. The universe `w` is arbitrary. The new embedding and the new normal
product are the compositions with the diffeomorphism, and the labelled data are the same. Both
directions of the diffeomorphism have smooth chart extensions at attained faces, and it restricts
to a diffeomorphism of each full leaf. -/
theorem copy (d : Development D I J g t ι F) (hd : d.Smooth) :
    ∃ (N : Type w) (_ : TopologicalSpace N) (_ : ChartedSpace H N) (_ : IsManifold I ∞ N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (Φ : M ≃ₘ^∞⟮I,I⟯ N)
      (g' : BilinearField I N) (t' : N → ℝ)
      (_ : ∀ s : J, ChartedSpace X (Leaf J.toDomain t' s))
      (_ : ∀ s : J, IsManifold S ∞ (Leaf J.toDomain t' s))
      (d' : Development D I J g' t' (Φ ∘ ι) (Φ ∘ F)),
      d'.Smooth ∧ inducedField I I Φ g' = g ∧ t' ∘ Φ = t ∧ (d.Admissible → d'.Admissible) ∧
      (HasChartExtensions I I Φ ∧ HasChartExtensions I I Φ.symm) ∧
      ∀ s : J, ∃ φ : Leaf J.toDomain t s ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t' s,
        ∀ p, (φ p).val = Φ p.val := by
  obtain ⟨N,⟨e⟩⟩ := carrier.{w} M
  refine ⟨Copy e,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    (diffeo e).symm,metric e g,t ∘ back e,leafCharts e,leafManifold e,development d e,
    smooth d e hd,symm_metric e,funext fun p => congrArg t (back_apply_symm e p),
    admissible d e,⟨extensions_symm e d.space.atlas,extensions e d.space.atlas⟩,
    fun s => ⟨(leafDiffeo e s).symm,fun _ => rfl⟩⟩

end Curvature.Terminal.Carrier
