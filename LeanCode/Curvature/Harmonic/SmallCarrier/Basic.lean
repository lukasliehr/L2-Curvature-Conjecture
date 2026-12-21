import Curvature.Harmonic.Chart
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of harmonic charts across carrier universes

In Step 1 of `sc:harmonic:radius-theorem`, a diffeomorphism points
from the new carrier to the original one. Pulling back both the metric
and the chart preserves the entire coordinate form on the same target.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.SmallCarrier

local notation "I" => 𝓘(ℝ, X)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] (e : Diffeomorph I I N M ∞)

/-- The chart carries its entire original Euclidean target. -/
def chart (χ : OpenPartialHomeomorph M X) : OpenPartialHomeomorph N X :=
  e.toHomeomorph.transOpenPartialHomeomorph χ

@[simp] theorem chart_source (χ : OpenPartialHomeomorph M X) :
    (chart e χ).source = e ⁻¹' χ.source := rfl

@[simp] theorem chart_target (χ : OpenPartialHomeomorph M X) :
    (chart e χ).target = χ.target := rfl

@[simp] theorem chart_apply (χ : OpenPartialHomeomorph M X) (x : N) :
    chart e χ x = χ (e x) := rfl

@[simp] theorem chart_symm_apply (χ : OpenPartialHomeomorph M X) (y : X) :
    (chart e χ).symm y = e.symm (χ.symm y) := rfl

@[simp] theorem chart_roundtrip (χ : OpenPartialHomeomorph N X) :
    chart e (chart e.symm χ) = χ := by
  apply OpenPartialHomeomorph.ext
  · intro x
    simp
  · intro y
    simp
  · ext x
    simp

def pull (g : BilinearField I M) : BilinearField I N :=
  fun x => pullForm (E := X) (mfderiv I I e x) (g (e x))

theorem pull_apply (g : BilinearField I M) (x : N) (u v : TangentSpace I x) :
    pull e g x u v = g (e x) (mfderiv I I e x u) (mfderiv I I e x v) := rfl

variable [IsManifold I ∞ M] [IsManifold I ∞ N]

omit [IsManifold I ∞ M] in
theorem chart_atlas {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) :
    chart e χ ∈ maximalAtlas I ∞ N := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas hχ).comp e.contMDiff.contMDiffOn fun _ hx => hx,
    e.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)⟩

omit [IsManifold I ∞ M] in
theorem coefficients (g : BilinearField I M) {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) :
    EqOn (Atlas.coefficients (chart e χ) (pull e g)) (Atlas.coefficients χ g) χ.target := by
  intro y hy
  have he : e ∘ (chart e χ).symm = χ.symm := by
    funext z
    exact e.apply_symm_apply _
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas (chart_atlas e hχ) hy).mdifferentiableAt
    (by simp)
  unfold Atlas.coefficients
  rw [← he,mfderiv_comp _ (e.mdifferentiable (by simp) _) hd]
  rfl

variable {g : BilinearField I M}

theorem riemannian (hg : IsRiemannian I g) : IsRiemannian I (pull e g) := by
  have hp (x : N) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < pull e g x v v :=
    hg.positive _ _ ((map_ne_zero_iff _
      (e.mfderivToContinuousLinearEquiv (by simp) x).injective).mpr hv)
  refine ⟨smoothMetric_iff_entries.mpr
    ⟨fun x u v => hg.symm (e x) _ _,?_,?_⟩,hp⟩
  · intro x u v h
    by_contra hne
    have hz : pull e g x (u-v) = 0 := by rw [map_sub,h,sub_self]
    exact (hp x (u-v) (sub_ne_zero.mpr hne)).ne' (DFunLike.congr_fun hz _)
  · intro χ hχ i j
    have ha := chart_atlas e.symm hχ
    have he := coefficients e g ha
    rw [chart_roundtrip] at he
    have hh := (smoothMetric_iff_entries.mp hg.toSmoothMetric).2.2 _ ha i j
    exact hh.congr fun y hy => by rw [he hy]

end Curvature.Harmonic.SmallCarrier
