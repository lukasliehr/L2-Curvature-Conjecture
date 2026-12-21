import Curvature.ClassicalLapse.FibreComparison
import Curvature.Hilbert.ManifoldEnergy

/-!
# Transporting the base-time scalar Sobolev inequality

Step 1 of `st:hilbert-b:nf-tensor-bounds`. Compare the dual norms of
the same differential, then use the equality of Borel volume measures.
The square-root loss is the only change in the Sobolev constant.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound tests chain_tests d_norm frame d)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g h : BilinearField I M} {hg : IsRiemannian I g} {hh : IsRiemannian I h}
    {C S : ℝ}

private theorem dual_gradient (hg : IsRiemannian I g) (f : M → ℝ) (x : M) :
    (hg.flat x).symm (mvfderiv I f x).toLinearMap = gradient I g f x := by
  apply (hg.flat x).injective
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.ext fun v => (hg.gradient_pairing f x v).symm

theorem gradient_transport (hg : IsRiemannian I g) (hh : IsRiemannian I h)
    (hC : 1 ≤ C) (hcomp : ∀ p v, C⁻¹ * g p v v ≤ h p v v ∧ h p v v ≤ C * g p v v)
    (f : M → ℝ) (x : M) :
    Real.sqrt (g x (gradient I g f x) (gradient I g f x)) ≤
      Real.sqrt C * Real.sqrt (h x (gradient I h f x) (gradient I h f x)) := by
  have hc := zero_lt_one.trans_le hC
  have he := (covector_comparison hg hh hC (hcomp x) (mvfderiv I f x).toLinearMap).1
  rw [dual_gradient hg,dual_gradient hh] at he
  rw [← Real.sqrt_mul hc.le,hg.gradient_pairing,hh.gradient_pairing]
  exact Real.sqrt_le_sqrt ((inv_mul_le_iff₀ hc).mp he)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

theorem test_length_mem (hg : IsRiemannian I g) (t : tests M) :
    MemLp (fun x => Real.sqrt (g x (gradient I g t.val x) (gradient I g t.val x))) 2
      (volumeMeasure hg) := by
  have he : (fun x => Real.sqrt (g x (gradient I g t.val x) (gradient I g t.val x))) =
      fun x => ‖d hg (frame hg) t.val x‖ := funext fun _ => (d_norm hg (frame hg) t.val _).symm
  rw [he]
  exact ((chain_tests hg (frame hg)).differential t).norm

theorem sobolev_transport (hS : SobolevBound hg S) (hC : 1 ≤ C)
    (hcomp : ∀ p v, C⁻¹ * g p v v ≤ h p v v ∧ h p v v ≤ C * g p v v)
    (he : volumeMeasure hh = volumeMeasure hg) :
    SobolevBound hh (S * Real.sqrt C) := by
  refine ⟨mul_nonneg hS.1 (Real.sqrt_nonneg _),fun t => ?_⟩
  have ht := hS.2 t
  rw [← he] at ht
  rw [mul_assoc]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hS.1)
  have hl := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (μ := volumeMeasure hh)
    (f := fun x => Real.sqrt (g x (gradient I g t.val x) (gradient I g t.val x)))
    (g := fun x => Real.sqrt (h x (gradient I h t.val x) (gradient I h t.val x)))
    (c := Real.sqrt C) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact gradient_transport hg hh hC hcomp t.val x) 2
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (test_length_mem hh t).2.ne) hl
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hs

end Curvature.ClassicalLapse
