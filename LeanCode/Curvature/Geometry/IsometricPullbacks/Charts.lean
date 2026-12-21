import Curvature.Geometry.IsometricPullbacks.Algebra

/-!
# Matched charts

For `st:fm208-1:isometric-pullbacks`, an arbitrary chart of the
target pulls back to a source chart with the same coordinate
domain. All mixed tensor entries agree there. Smoothness transfers
also on a smaller open set.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}
local notation "I" => 𝓘(ℝ,E)
open Atlas

variable {χ : OpenPartialHomeomorph N E} {p : M}

def chart (χ : OpenPartialHomeomorph N E) : OpenPartialHomeomorph M E :=
  e.toHomeomorph.transOpenPartialHomeomorph χ

@[simp] theorem chart_source (χ : OpenPartialHomeomorph N E) :
    (chart e χ).source = e ⁻¹' χ.source := rfl

@[simp] theorem chart_target (χ : OpenPartialHomeomorph N E) :
    (chart e χ).target = χ.target := rfl

@[simp] theorem chart_apply (χ : OpenPartialHomeomorph N E) (x : M) :
    chart e χ x = χ (e x) := rfl

@[simp] theorem chart_symm_apply (χ : OpenPartialHomeomorph N E) (y : E) :
    (chart e χ).symm y = e.symm (χ.symm y) := rfl

@[simp] theorem chart_roundtrip (χ : OpenPartialHomeomorph M E) :
    chart e (chart e.symm χ) = χ := by
  apply OpenPartialHomeomorph.ext
  · intro x
    simp
  · intro y
    simp
  · ext x
    simp

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chart_atlas (hχ : χ ∈ maximalAtlas I ∞ N) : chart e χ ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas hχ).comp e.contMDiff.contMDiffOn fun _ hx => hx,
    e.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)⟩

theorem differential (hχ : χ ∈ maximalAtlas I ∞ N) (hp : e p ∈ χ.source) (v : TangentSpace I p) :
    Atlas.differential (chart_atlas e hχ) hp v =
      Atlas.differential hχ hp (tangent e p v) :=
  mfderiv_comp_apply p ((contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp))
    (e.mdifferentiable (by simp) p) v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

omit [Fintype ι] [DecidableEq ι] in
theorem mapped_basis (hχ : χ ∈ maximalAtlas I ∞ N) (hp : e p ∈ χ.source) :
    (coordinateBasis (chart_atlas e hχ) (p := p) hp b).map (tangent e p) =
      coordinateBasis hχ hp b := by
  ext1 i
  apply (Atlas.differential hχ hp).injective
  rw [Basis.map_apply,← differential e hχ hp,coordinateBasis_apply,coordinateBasis_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

variable [FiniteDimensional ℝ E]

theorem entries (hχ : χ ∈ maximalAtlas I ∞ N) (A : Tensor.Field E N r s)
    (i : Fin r → ι) (j : Fin s → ι) :
    EqOn (Tensor.inChart b (chart e χ) (pull e A) i j) (Tensor.inChart b χ A i j) χ.target := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (chart e χ).surjOn hy
  have hx' : e x ∈ χ.source := hx
  rw [Tensor.inChart_apply b (chart_atlas e hχ) hx,components,mapped_basis e b hχ hx',
    chart_apply,Tensor.inChart_apply b hχ hx']

variable [IsManifold 𝓘(ℝ,E) ∞ N]

theorem pull_regular {k : ℕ∞ω} {A : Tensor.Field E N r s} {U : Set N}
    (hA : Tensor.RegularOn b k A U) : Tensor.RegularOn b k (pull e A) (e ⁻¹' U) := by
  intro ψ hψ i j
  have hχ := chart_atlas e.symm hψ
  have hh := entries e b hχ A i j
  rw [chart_roundtrip] at hh
  exact (hA _ hχ i j).congr fun _ hx => hh hx.1

variable {g : BilinearField 𝓘(ℝ,E) M} {h : BilinearField 𝓘(ℝ,E) N}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem metric_apply (he : inducedField I I e h = g) (p : M) (u v : TangentSpace I p) :
    g p u v = h (e p) (mfderiv I I e p u) (mfderiv I I e p v) := by
  rw [← he,inducedField_apply]

omit [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem coefficients (he : inducedField I I e h = g) (hχ : χ ∈ maximalAtlas I ∞ N) :
    EqOn (Atlas.coefficients (chart e χ) g) (Atlas.coefficients χ h) χ.target := by
  intro y hy
  have he' : e ∘ (chart e χ).symm = χ.symm := funext fun _ => e.apply_symm_apply _
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas (chart_atlas e hχ) hy).mdifferentiableAt
    (by simp)
  unfold Atlas.coefficients
  rw [← he',mfderiv_comp _ (e.mdifferentiable (by simp) _) hd,← he]
  rfl

end Curvature.IsometricPullback
