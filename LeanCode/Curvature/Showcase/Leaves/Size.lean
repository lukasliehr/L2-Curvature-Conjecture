import Curvature.Showcase.Data.Volume
import Curvature.Introduction.Development.Cuts.Basic
import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.Geometry.IsometricPullbacks.Distance

/-!
# The leaves in the labels: completeness, volume radius and second form

At every time `s` of a spacetime with the fields `n`, `γ`, `κ` in the labels (`Represents`), the map
`x ↦ F(s,x)` is an isometry of `(S, γ s)` with the leaf at time `s`, and it carries `κ s` to the
second form of the leaf. So the leaf is complete if and only if `(S, γ s)` is, the volume radii at
scale one agree, and the `L²` norms of the covariant derivatives of the two second forms agree. The
clock only has to be `C¹`.
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section

universe u v w z

namespace Curvature.Showcase.Represents

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (R : Represents h P T n γ κ) (s : J)

include R

omit [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] in
theorem time_mem : s.val ∈ Icc 0 T := R.carrier.le s.property

/-- The labels are an isometry of `(S, γ s)` with the leaf at time `s`. -/
theorem leaf_metric : inducedField 𝓘₃ 𝓘₃ (P.diffeo h s)
    (inducedField 𝓘₃ I (Temporal.inclusion J t s) g) = (γ s).inner :=
  (P.metric_pullback h s).symm.trans (R.metric s (R.time_mem s))

/-- The labels carry `κ s` to the second form of the leaf at time `s`. -/
theorem leaf_second :
    inducedField 𝓘₃ 𝓘₃ (P.diffeo h s) (h.spacelike s).k = κ s :=
  (P.second_pullback h s).symm.trans (R.second s (R.time_mem s))

/-- The second form at a fixed time is a smooth tensor on the labels. -/
theorem regular_second :
    Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField (κ s)) := by
  rw [← R.second s (R.time_mem s)]
  exact (P.spacelike h s).k_regular Initial.basis

/-- `(S, γ s)` is complete if and only if the leaf at time `s` is complete. -/
theorem complete_iff : Complete (γ s) ↔ (h.slab.slice_metric s).LengthComplete :=
  (Showcase.complete_iff (γ s) (isRiemannian (γ s))).trans
    (IsometricPullback.complete_iff (P.diffeo h s) (isRiemannian (γ s)) (h.slab.slice_metric s)
      (R.leaf_metric s))

variable [SecondCountableTopology S] [SecondCountableTopology M]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace M] [BorelSpace M]

/-- The volume radius of `(S, γ s)` is the volume radius of the leaf at time `s`, at scale one. -/
theorem radius_eq :
    letI : SecondCountableTopology (Temporal.Leaf J t s) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    volumeRadius (γ s) = Curvature.volumeRadius (h.slab.slice_metric s) 1 := by
  letI : SecondCountableTopology (Temporal.Leaf J t s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact (volumeRadius_eq (γ s) (isRiemannian (γ s))).trans
    (IsometricPullback.volumeRadius_eq (P.diffeo h s) (isRiemannian (γ s))
      (h.slab.slice_metric s) (R.leaf_metric s) 1)

/-- The `L²` norm of `∇κ` on `(S, γ s)` is the `L²` norm of the covariant derivative of the second
form on the leaf at time `s`. -/
theorem tensorL2_covJets (hγ : IsRiemannian 𝓘₃ (γ s).inner)
    (hκ : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField (κ s))) :
    hγ.tensorL2 (hγ.covJets hκ 1) = h.secondDerivativeSize s := by
  letI : SecondCountableTopology (Temporal.Leaf J t s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have he := IsometricPullback.covariant_size (P.diffeo h s) hγ (h.slab.slice_metric s)
    (R.leaf_metric s) hκ ((h.spacelike s).k_regular Initial.basis)
    (IsometricPullback.form (P.diffeo h s) (R.leaf_second s)) 1
  rw [he, IsRiemannian.covJets_succ, IsRiemannian.covJets_zero]
  rfl

/-- The comparison of the `L²` norms of `∇k`, from the formula for the length of `∇κ` in the
preferred charts. -/
theorem secondForm_from
    (hf : ∀ (hγ : IsRiemannian 𝓘₃ (γ s).inner)
      (hκ : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField (κ s))) (x : S),
      tensorSq (γ s) (κ s) x 1 = hγ.tensorNorm (hγ.covJets hκ 1 x) ^ 2) :
    L2 (γ s) (tensorSq (γ s) (κ s) · 1) = h.secondDerivativeSize s :=
  (L2_eq_tensorL2 (γ s) (isRiemannian (γ s)) _ (hf (isRiemannian (γ s)) (R.regular_second s))).trans
    (R.tensorL2_covJets s _ _)

end Curvature.Showcase.Represents
