import Curvature.Green.Energy.Integrability

/-!
# Compact scalar tests and the geometric chain rule

The pointwise rule for `st:green:conventions` (6) holds without a
global bound on the derivative of the scalar composition. Such a bound
also gives the corresponding L² estimate with the same constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.Energy

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {F : ℝ → ℝ} (t : tests M)

theorem chain (hF : ContDiff ℝ ∞ F) (x : M) :
    mvfderiv I (F ∘ t.val) x = deriv F (t.val x) • mvfderiv I t.val x := by
  have hc := mfderiv_comp x (hF.contMDiff.mdifferentiable (by simp) (t.val x))
    ((smooth t).mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv] at hc
  apply ContinuousLinearMap.ext
  intro v
  refine (DFunLike.congr_fun hc v).trans ?_
  change fderiv ℝ F (t.val x) (mvfderiv I t.val x v) =
    deriv F (t.val x) * mvfderiv I t.val x v
  exact fderiv_eq_deriv_mul

def composeTest (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0) : tests M :=
  ⟨F ∘ t.val,hF.contMDiff.comp (smooth t),(compact t).comp_left h₀⟩

theorem compose_support (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0) :
    tsupport (composeTest t hF h₀).val ⊆ tsupport t.val := by
  apply closure_mono
  intro x hx
  exact fun h => hx (by change F (t.val x) = 0; rw [h,h₀])

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] {g : BilinearField I M}
    (hg : IsRiemannian I g)

theorem test_mem : MemLp (covectorLength g (mvfderiv I t.val)) 2 (volumeMeasure hg) := by
  have he : covectorLength g (mvfderiv I t.val) =
      fun x => ‖differential hg (frame hg) t x‖ := by
    funext x
    rw [covectorLength_eq hg]
    exact (d_norm hg (frame hg) t.val x).symm
  rw [he]
  exact ((chain_tests hg (frame hg)).differential t).norm

theorem test_chain (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0) {C : ℝ}
    (hb : ∀ s, |deriv F s| ≤ C) :
    ∃ r : tests M, r.val = F ∘ t.val ∧ tsupport r.val ⊆ tsupport t.val ∧
      (∀ x, mvfderiv I r.val x = deriv F (t.val x) • mvfderiv I t.val x) ∧
      MemLp (covectorLength g (mvfderiv I r.val)) 2 (volumeMeasure hg) ∧
      eLpNorm (covectorLength g (mvfderiv I r.val)) 2 (volumeMeasure hg) ≤
        ENNReal.ofReal C * eLpNorm (covectorLength g (mvfderiv I t.val)) 2 (volumeMeasure hg) := by
  let r := composeTest t hF h₀
  refine ⟨r,rfl,compose_support t hF h₀,chain t hF,test_mem r hg,?_⟩
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  refine .of_forall fun x => ?_
  have he (f : M → ℝ) : ‖covectorLength g (mvfderiv I f) x‖ = ‖d hg (frame hg) f x‖ := by
    rw [covectorLength_eq hg,Real.norm_of_nonneg (Real.sqrt_nonneg _),d_norm]
    rfl
  change ‖covectorLength g (mvfderiv I (F ∘ t.val)) x‖ ≤ C * ‖covectorLength g (mvfderiv I t.val) x‖
  rw [he,he,d_comp hg (frame hg) t hF,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

end Curvature.Green.Energy
