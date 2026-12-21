import Curvature.Introduction.Development
import Curvature.Geometry.IsometricPullbacks.Algebra
import Curvature.Geometry.ObserverTensor
import Curvature.Geometry.BorelNorm.Jets

/-!
# Ambient tensor lengths through a cut

For `st:fd208-1:slabs-cutoffs`, the full tangent equivalence of the
inclusion carries the cut normal to the original normal. Thus it
preserves the positive observer form on every slot. Apply the identity
of ambient curvature jets also at the newly introduced time faces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.TimeCut.Structure

open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    (C : Structure I t K)

def cutLinear (p : Cut t K) :
    letI := C.charts
    TangentSpace R p ≃ₗ[ℝ] TangentSpace I p.val :=
  letI := C.charts
  (C.invertible p).choose.toLinearEquiv

theorem cutLinear_apply (p : Cut t K) :
    letI := C.charts
    ∀ v, C.cutLinear p v = mfderiv R I Subtype.val p v := by
  letI := C.charts
  intro v
  exact DFunLike.congr_fun (C.invertible p).choose_spec v

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Temporal.Space I g J t) (hK : K.carrier ⊆ J.carrier)

theorem observer_form (p : Cut t K) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    let B := C.temporalSpace h hK
    ∀ u v, B.slab.metric.observerFlat (B.slab.unit p) u v =
      h.slab.metric.observerFlat (h.slab.unit p.val) (C.cutLinear p u) (C.cutLinear p v) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  intro B u v
  rw [IsLorentzian.observerFlat_apply,IsLorentzian.observerFlat_apply]
  simp only [C.cutLinear_apply,C.metric_apply,restricted,C.normal h.slab.metric h.slab.clock]

theorem observer_norm {r s : ℕ} (p : Cut t K) (A : Tensor (TangentSpace I p.val) r s) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    let B := C.temporalSpace h hK
    B.slab.metric.observerNorm (B.slab.unit p) (IsometricPullback.fibre (C.cutLinear p) r s A) =
      h.slab.metric.observerNorm (h.slab.unit p.val) A := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := tangent_finite I p.val
  intro B
  obtain ⟨_,hb⟩ := B.slab.metric.frame p
  obtain ⟨b,hv,ho⟩ := hb.adapt (B.slab.metric.symm p) (B.slab.unit p)
  have he (i j) : B.slab.metric.observerFlat (B.slab.unit p) (b i) (b j) =
      if i = j then 1 else 0 := by
    have H := ho.ortho i j
    rw [hv] at H
    exact H
  have he' (i j) : h.slab.metric.observerFlat (h.slab.unit p.val)
      (b.map (C.cutLinear p) i) (b.map (C.cutLinear p) j) = if i = j then 1 else 0 :=
    (C.observer_form h hK p (b i) (b j)).symm.trans (he i j)
  rw [IsLorentzian.observerNorm,IsLorentzian.observerNorm,
    Tensor.metricNorm_ortho he,Tensor.metricNorm_ortho he',IsometricPullback.components_fibre]

theorem curvature_pullback (p : Cut t K) (j : ℕ) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    let B := C.temporalSpace h hK
    B.slab.metric.jetTensor j p =
      IsometricPullback.fibre (C.cutLinear p) 0 (4+j) (h.slab.metric.jetTensor j p.val) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := tangent_finite I p.val
  letI := tangent_finite R p
  intro B
  apply (Tensor.components (finBasis ℝ (TangentSpace R p)) _ _).injective
  funext ij
  rw [Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,IsometricPullback.evaluate_fibre,
    SmoothMetric.jetTensor,SmoothMetric.jetTensor,← Tensor.covariant_apply,← Tensor.covariant_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have hd : finrank ℝ Model = finrank ℝ E := by
    rw [h.slab.dimension,finrank_euclideanSpace_fin]
  simp only [Function.comp_def,C.cutLinear_apply]
  exact B.slab.metric.jet_map h.slab.metric.toSmoothMetric (C.smooth.mdifferentiable (by simp))
    C.extensions hd (C.metric_apply g) j p _

theorem curvature_length (p : Cut t K) (j : ℕ) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    let B := C.temporalSpace h hK
    B.slab.metric.observerNorm (B.slab.unit p) (B.slab.metric.jetTensor j p) =
      h.slab.metric.observerNorm (h.slab.unit p.val) (h.slab.metric.jetTensor j p.val) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  intro B
  rw [C.curvature_pullback h hK]
  exact C.observer_norm h hK p _

end Curvature.TimeCut.Structure
