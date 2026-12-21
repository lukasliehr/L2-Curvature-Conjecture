import Curvature.Green.Inverse.Basic
import Curvature.Green.Energy.Local

/-!
# The weak equation for the inverse of the negative Laplacian

`st:green:operator` (part03.tex, lines 3030–3067). The energy
equation and its compact smooth test form are equivalent by density.
Representatives of the solution and the source can vary independently.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

variable (h : SobolevBound hg S)

theorem inverse_test (f : Source hg) (t : tests M) :
    (∫ x, pair g (covector (inverse h f)) (mvfderiv I t.val) x ∂volumeMeasure hg) =
      ∫ x, f x * t.val x ∂volumeMeasure hg := by
  have he := inverse_pair h f (Energy.test h t)
  rw [Energy.pair_integral] at he
  refine (integral_congr_ae ?_).trans (he.trans (integral_congr_ae ?_))
  · filter_upwards [Energy.test_covector h t] with x hx using by simp [pair,hx]
  exact EventuallyEq.rfl.mul (Energy.test_value h t)

theorem inverse_weak {f : Source hg} {F U : M → ℝ}
    (hf : F =ᵐ[volumeMeasure hg] f) (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U) :
    HasH1Loc hg univ U (covector (inverse h f)) ∧ ∀ t : tests M,
      (∫ x, pair g (covector (inverse h f)) (mvfderiv I t.val) x ∂volumeMeasure hg) =
        ∫ x, F x * t.val x ∂volumeMeasure hg :=
  ⟨Energy.hasH1Loc_of_ae _ hu isOpen_univ,fun t =>
    (inverse_test h f t).trans (integral_congr_ae (hf.symm.mul EventuallyEq.rfl))⟩

theorem inverse_test_unique (f : Source hg) (u : Space h)
    (hu : ∀ t : tests M,
      (∫ x, pair g (covector u) (mvfderiv I t.val) x ∂volumeMeasure hg) =
        ∫ x, f x * t.val x ∂volumeMeasure hg) :
    u = inverse h f := by
  have he : (fun v => ⟪u,v⟫) = fun v => ⟪inverse h f,v⟫ := by
    refine (Energy.test_dense h).equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext fun t => ?_)
    dsimp only [Function.comp_apply]
    rw [Energy.pair_integral,Energy.pair_integral]
    refine (integral_congr_ae ?_).trans (((hu t).trans (inverse_test h f t).symm).trans
      (integral_congr_ae ?_))
    all_goals filter_upwards [Energy.test_covector h t] with x hx using by simp [pair,hx]
  exact (InnerProductSpace.toDual ℝ (Space h)).injective
    (ContinuousLinearMap.ext fun v => congrFun he v)

theorem inverse_length (f : Source hg) :
    (eLpNorm (covectorLength g (covector (inverse h f))) 2 (volumeMeasure hg)).toReal ≤
      S * ‖f‖ := (Energy.norm_eq _).symm.trans_le (inverse_norm h f)

theorem inverse_symm_ae {f k : Source hg} {F K U V : M → ℝ}
    (hf : F =ᵐ[volumeMeasure hg] f) (hk : K =ᵐ[volumeMeasure hg] k)
    (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U)
    (hv : ⇑(inverse h k).value =ᵐ[volumeMeasure hg] V) :
    (∫ x, K x * U x ∂volumeMeasure hg) = ∫ x, F x * V x ∂volumeMeasure hg :=
  (integral_congr_ae (hk.mul hu.symm)).trans ((inverse_symm h f k).trans
    (integral_congr_ae (hf.symm.mul hv)))

end Curvature.Green
