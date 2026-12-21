import Curvature.Introduction.Development

/-!
# Smooth clock strips and their full fibres

For `st:xt-001:clock-strip`, keep the cut on the actual subtype. The
smooth normal product theorem on the restricted development identifies
its prescribed parametrization, including the inverse through both
attained faces. The leaf map forgets only the strip membership proof.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J K : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hK : K.carrier ⊆ J.carrier)

/-- The clock and both inverse projections are those of the original
product. The forward and inverse smoothness statements are in the
real-time charts of `Temporal.ProductConclusion`. -/
theorem clock_strip (hd : d.Smooth) :
    let C := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    let G := d.product.restrict (K := K.toDomain) hK
    let P := (d.restrict (K := K) hK).product
    let i := (Subtype.val : Cut t K.toDomain → M)
    ContMDiff R I ∞ i ∧ HasChartExtensions R I i ∧
    (∀ p, (mfderiv R I i p).IsInvertible) ∧
    Temporal.ProductConclusion R (C.metric g) K.toDomain (restricted t K.toDomain)
      ⟨0,K.zero⟩ (d.cutInitial K) G ∧
    (∀ (s : K) x, i (P.homeo (s,x)) = F ((K.inclusion hK s).val,x)) ∧
    (∀ p, P.homeo.symm p = (⟨t p.val,p.property⟩, d.product.label (i p))) ∧
    (∀ x, P.homeo (⟨0,K.zero⟩,x) = d.cutInitial K x) ∧
    ∀ s : K,
      let e := leafDiffeomorph (t := t) (K := K.toDomain) (J := J.toDomain) hK s
      let j := inclusion K.toDomain (restricted t K.toDomain) s
      let j' := inclusion J.toDomain t (K.inclusion hK s)
      i ∘ j = j' ∘ e ∧
      (∀ p v, mfderiv R I i (j p) (mfderiv S R j p v) =
        mfderiv S I j' (e p) (mfderiv S S e p v)) ∧
      inducedField S R j (C.metric g) = inducedField S S e (inducedField S I j' g) := by
  let C := TimeCut.restrict d.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  have B := d.restrict (K := K) hK
  have hb : B.Smooth := d.smooth_restrict (K := K) hK hd
  refine ⟨C.smooth,C.extensions,C.invertible,B.smooth_product hb,
    fun s x => d.product.restrict_val (K := K.toDomain) hK s.property x,
    C.inverse_product d.space d.product hK,B.initial,fun s => ?_⟩
  exact ⟨rfl,C.leaf_deriv d.space hK s,C.leaf_isometry d.space hK s⟩

end Curvature.Development
