import Curvature.Green.Weak.Basic
import Curvature.Green.Conventions.Test
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Weak differentials under isometries

For `st:green:conventions` (3) and the leafwise inverse of `st:strategyoftheproof:setting`.
A smooth isometry pulls back covector fields with their lengths and pairings, and carries
weak differentials to weak differentials.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)

local notation "I" => 𝓘(ℝ,X)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M]
    [ChartedSpace X N] (e : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) M N ∞)

/-- The pullback of a covector field. -/
def pullCovector (q : Covector N) : Covector M := fun x => (q (e x)).comp (mfderiv I I e x)

theorem pullCovector_apply (q : Covector N) (x : M) (u : TangentSpace I x) :
    pullCovector e q x u = q (e x) (mfderiv I I e x u) := rfl

/-- The differential of a composition is the pullback of the differential. -/
theorem pull_differential {f : N → ℝ} (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (x : M) :
    mvfderiv I (f ∘ e) x = pullCovector e (mvfderiv I f) x :=
  mfderiv_comp x (hf (e x)) (e.mdifferentiable (by simp) x)

variable {g : BilinearField I M} {h : BilinearField I N}

section Fibre
variable [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N]
    (hg : IsRiemannian I g) (hh : IsRiemannian I h) (he : inducedField I I e h = g)
include hg hh he

theorem pull_inverse (q : Covector N) (x : M) :
    mfderiv I I e x ((g x).inverse (pullCovector e q x)) = (h (e x)).inverse (q (e x)) := by
  have h₁ : g x ((g x).inverse (pullCovector e q x)) = pullCovector e q x :=
    (hg.toSmoothMetric.invertible x).self_apply_inverse _
  have h₂ : h (e x) (mfderiv I I e x ((g x).inverse (pullCovector e q x))) = q (e x) := by
    ext w
    obtain ⟨u,rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective w
    exact (IsometricPullback.metric_apply e he x _ u).symm.trans (DFunLike.congr_fun h₁ u)
  rw [← h₂,(hh.toSmoothMetric.invertible (e x)).inverse_apply_self]

theorem pull_pair (q b : Covector N) (x : M) :
    pair g (pullCovector e q) (pullCovector e b) x = pair h q b (e x) :=
  congrArg (q (e x)) (pull_inverse e hg hh he b x)

theorem pull_length (q : Covector N) (x : M) :
    covectorLength g (pullCovector e q) x = covectorLength h q (e x) :=
  congrArg Real.sqrt (pull_pair e hg hh he q q x)

end Fibre

theorem pull_entries {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)
    (q : Covector N) {y : X} (hy : y ∈ χ.target) :
    entries χ (pullCovector e q) y = entries (IsometricPullback.chart e.symm χ) q y := by
  have hd : MDifferentiableAt I I χ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  exact (congrArg (q (e (χ.symm y))) (mfderiv_comp_apply y
    (e.mdifferentiable (by simp) (χ.symm y)) hd (axis i))).symm

variable [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [T2Space N]
    (hg : IsRiemannian I g) (hh : IsRiemannian I h) (he : inducedField I I e h = g)
include hg hh he

omit [T2Space M] [T2Space N] in
theorem pull_volume : MeasurePreserving e (volumeMeasure hg) (volumeMeasure hh) :=
  IsometricPullback.measure_preserving e hg hh he (EuclideanSpace.basisFun (Fin 3) ℝ)

omit [T2Space M] [T2Space N] in
theorem pull_local {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : N → F}
    (hf : LocalLp (volumeMeasure hh) univ p f) : LocalLp (volumeMeasure hg) univ p (f ∘ e) := by
  intro K _ hK
  exact (hf (e '' K) (subset_univ _) (hK.image e.continuous)).comp_measurePreserving
    ((pull_volume e hg hh he).restrict_image_emb e.toHomeomorph.measurableEmbedding K)

omit [T2Space M] [T2Space N] in
/-- Weak differentials pull back under an isometry. -/
theorem WeakDifferential.pull {f : N → ℝ} {q : Covector N}
    (hf : WeakDifferential hh univ f q) :
    WeakDifferential hg univ (f ∘ e) (pullCovector e q) := by
  refine ⟨isOpen_univ,pull_local e hg hh he hf.value,⟨?_,?_⟩,?_⟩
  · rw [show covectorLength g (pullCovector e q) = covectorLength h q ∘ e from
      funext (pull_length e hg hh he q)]
    exact pull_local e hg hh he hf.differential.length
  · intro χ hχ _ i
    refine (hf.differential.measurable _ (IsometricPullback.chart_atlas e.symm hχ)
      (subset_univ _) i).congr ?_
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    rw [pull_entries e hχ q hy]
  · intro χ hχ _ i
    refine (hf.chart _ (IsometricPullback.chart_atlas e.symm hχ) (subset_univ _) i).congr
      (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    rw [pull_entries e hχ q hy]

end Curvature.Green
