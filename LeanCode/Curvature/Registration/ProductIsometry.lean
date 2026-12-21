import Curvature.Registration.ProductIsometry.Closure
import Curvature.Registration.ProductIsometry.Cut

/-!
# Matching the labelled cuts of two developments

Step 3 of `st:P0-match:causal:local` and Step 3 of `st:zp-s030:strip`.
The isometry from B to A sends every common clock and label pair
to itself in product coordinates. The equality of spatial metrics
and lapse is required only in the interior of the retained interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    {J J' : Time.Forward} {g : BilinearField I M} {f : BilinearField I' N}
    {t : M → ℝ} {u : N → ℝ} {D : MaximalData} {ι : D.M → M} {ι' : D.M → N}
    {F : ℝ × D.M → M} {G : ℝ × D.M → N}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain u s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain u s)]
    (dA : Development D I J g t ι F) (dB : Development D I' J' f u ι' G)

theorem product_isometry (K : Time.Forward) (hKA : K.carrier ⊆ J.carrier)
    (hKB : K.carrier ⊆ J'.carrier) (hdA : dA.Smooth) (hdB : dB.Smooth)
    (he : ∀ r ∈ interior K.carrier, dA.product.metric r = dB.product.metric r ∧
      ∀ x, dA.product.rate x r = dB.product.rate x r) :
    let A := TimeCut.restrict dA.space (K := K.toDomain) hKA
    let B := TimeCut.restrict dB.space (K := K.toDomain) hKB
    letI := A.charts
    letI := A.manifold
    letI := B.charts
    letI := B.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hKA
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hKA
    letI := leafCharts (t := u) (K := K.toDomain) (J := J'.toDomain) hKB
    letI := leafManifold (t := u) (K := K.toDomain) (J := J'.toDomain) hKB
    let dA' := dA.restrict (K := K) hKA
    let dB' := dB.restrict (K := K) hKB
    ∃ ψ : Isomorphism dB' dA',
      ∀ (s : K) x, ψ.map (dB'.product.homeo (s,x)) = dA'.product.homeo (s,x) := by
  intro A B
  letI := A.charts
  letI := A.manifold
  letI := B.charts
  letI := B.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hKA
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hKA
  letI := leafCharts (t := u) (K := K.toDomain) (J := J'.toDomain) hKB
  letI := leafManifold (t := u) (K := K.toDomain) (J := J'.toDomain) hKB
  intro dA' dB'
  have hc := dA.product.coefficients_closure dB.product dA.space dB.space hKA hKB
    interior_subset K.subset_closure_interior he
  obtain ⟨ψ,hf,hb,hm,ht,hp⟩ := A.product_isometry B dA.space dB.space dA.product dB.product
    hKA hKB hdA hdB dA.cauchy dB.cauchy hc
  refine ⟨⟨ψ,hf,hb,?_,ht,?_⟩,hp⟩
  · intro p v w
    exact congrArg (fun q : BilinearField R (Cut u K.toDomain) => q p v w) hm
  · funext x
    exact (congrArg ψ (dB'.initial x).symm).trans
      ((hp ⟨0,K.zero⟩ x).trans (dA'.initial x))

end Curvature.Development
