import Curvature.Einstein.Cap.Spacelike

/-!
# Relabelling the second boundary patch

In Proposition 27.26 the two open leaves can have different carriers.
Pull back the second parametrization along the specified diffeomorphism.
Both fundamental forms transform tensorially, including the derivative
of the unit normal computed in the ambient charts.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N Q M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace Q] [ChartedSpace Space Q]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

namespace Face

open Hypersurface
variable (B : Face Q P ε) (ψ : N ≃ₘ^∞⟮S,S⟯ Q)

theorem relabel_deriv (p : N) :
    mfderiv S R (B.j ∘ ψ) p = (mfderiv S R B.j (ψ p)).comp (mfderiv S S ψ p) :=
  mfderiv_comp _ (B.smooth.mdifferentiable (by simp) _) (ψ.contMDiff.mdifferentiable (by simp) _)

def relabel : Face N P ε where
  g := B.g
  j := B.j ∘ ψ
  T p := B.T (ψ p)
  o := B.o
  sign := B.sign
  atlas := B.atlas
  metric := B.metric
  vacuum := B.vacuum
  embedding := B.embedding.comp ψ.toHomeomorph.isEmbedding
  smooth := B.smooth.comp ψ.contMDiff
  positive p v hv := by
    have hh := B.positive (ψ p) (mfderiv S S ψ p v)
      ((map_ne_zero_iff _ (ψ.mfderivToContinuousLinearEquiv (by simp) p).injective).mpr hv)
    rw [inducedField_apply,B.relabel_deriv]
    exact hh
  boundary p := B.boundary _
  relative := by
    rw [range_comp,show range ψ = univ from ψ.surjective.range_eq,image_univ]
    exact B.relative
  unit p := B.unit _
  normal p v := by
    rw [B.relabel_deriv]
    exact B.normal _ _
  future p := B.future _
  inward p := B.inward _

theorem relabel_h : (B.relabel ψ).h = inducedField S S ψ B.h := by
  funext p
  ext u v
  change inducedField S R (B.j ∘ ψ) B.g p u v = _
  rw [inducedField_apply,B.relabel_deriv]
  rfl

variable [IsManifold S ∞ Q]

theorem relabel_along (p : N) (u : TangentSpace S p) :
    derivativeAlong S R B.metric.toSmoothMetric (B.j ∘ ψ) (fun q => B.T (ψ q)) p u =
    derivativeAlong S R B.metric.toSmoothMetric B.j B.T (ψ p) (mfderiv S S ψ p u) := by
  let a := B.j (ψ p)
  let Y := fun q => chartD R a (B.j q) (B.T q)
  have hy : MDifferentiableAt S 𝓘(ℝ,X) Y (ψ p) := by
    have hm : ψ p ∈ B.j ⁻¹' (extChartAt R a).source := mem_extChartAt_source a
    exact ((B.normal_smooth a).contMDiffAt
      (((isOpen_extChartAt_source a).preimage B.smooth.continuous).mem_nhds hm)
      ).mdifferentiableAt (by simp)
  have hd := mfderiv_comp p hy (ψ.contMDiff.mdifferentiable (by simp) p)
  dsimp only [derivativeAlong]
  erw [hd,B.relabel_deriv]
  rfl

theorem relabel_k : (B.relabel ψ).k = inducedField S S ψ B.k := by
  funext p
  ext u v
  change secondForm S R B.metric.toSmoothMetric (B.j ∘ ψ) (fun q => B.T (ψ q)) p u v = _
  rw [secondForm_apply,B.relabel_along,B.relabel_deriv,inducedField_apply,k,secondForm_apply]
  rfl

end Face

theorem compatible_relabel [IsManifold S ∞ Q] {A : Face N M ε} {B : Face Q P ε}
    (ψ : N ≃ₘ^∞⟮S,S⟯ Q) (hh : A.h = inducedField S S ψ B.h)
    (hk : A.k = inducedField S S ψ B.k) : Compatible A (B.relabel ψ) :=
  ⟨hh.trans (B.relabel_h ψ).symm,hk.trans (B.relabel_k ψ).symm⟩

end Curvature.Einstein.Cap
