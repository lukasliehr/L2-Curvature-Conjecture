import Curvature.Calculus.LapseEnergy.Tests
import Curvature.Green.LogLapse.Bochner.Regularize

/-!
# The lapse differential on the support of a cutoff

Part 20, `st:fd207-2:kinetic-bound` (1). Testing by the product
of the squared cutoff and the lapse uses only compact integrals.
Young's inequality keeps the factor two in the final norm bound.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure laplacian)
open Green (pair)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {η n : M → ℝ}

private theorem young {A B C D u : ℝ} (ha : 0 ≤ A)
    (hu : u ∈ Ioc (0:ℝ) 1) (hd : |D| ≤ B*C) :
    (A*C)^2 ≤ 4*B^2 + 2*(A*A*C ^ 2 + u*(A*D + A*D)) := by
  have he : -(B*C) ≤ u*D := neg_le_of_abs_le (by
    rw [abs_mul,abs_of_pos hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hd)
  linarith only [mul_le_mul_of_nonneg_left he ha,sq_nonneg (A*C-2*B)]

theorem local_point (hη : ContMDiff I R ∞ η) (hn : ContMDiff I R ∞ n)
    (x : M) (ha : 0 ≤ η x) (hb : n x ∈ Ioc (0:ℝ) 1) :
    (η x * hg.differentialNorm n x)^2 ≤ 4 * (hg.differentialNorm η x)^2 +
      2 * pair g (mvfderiv I n) (mvfderiv I (η*η*n)) x := by
  have he : mvfderiv I n x (gradient I g n x) = hg.differentialNorm n x ^ 2 := by
    rw [← Green.LapseEnergy.energy_length hg,Green.covectorLength_sq hg]
    rfl
  rw [Green.pair_symm hg]
  change _ ≤ _ + 2 * mvfderiv I (η*η*n) x (gradient I g n x)
  rw [mvfderiv_mul ((hη.mul hη).mdifferentiable (by simp) x)
    (hn.mdifferentiable (by simp) x),mvfderiv_mul (hη.mdifferentiable (by simp) x)
    (hη.mdifferentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Pi.mul_apply,he]
  exact young ha hb
    (Green.LogLapse.gradient_pair_le hg η n x)

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem local_lapse (hη : ContMDiff I R ∞ η) (hk : HasCompactSupport η)
    (ha : ∀ x, 0 ≤ η x) (hn : ContMDiff I R ∞ n) (hb : ∀ x, n x ∈ Ioc (0:ℝ) 1)
    (hΔ : ∀ x, 0 ≤ laplacian hg n x) :
    eLpNorm (fun x => η x * hg.differentialNorm n x) 2 (volumeMeasure hg) ≤
      2 * eLpNorm (hg.differentialNorm η) 2 (volumeMeasure hg) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  let z := η*η*n
  let a := fun x => η x * hg.differentialNorm n x
  have hz : Green.Test univ ∞ z :=
    (Green.test_univ z).mpr ⟨(hη.mul hη).mul hn,hk.mul_right.mul_right⟩
  obtain ⟨hi,he⟩ := Green.MaximumPrinciple.parts hg hn hz
  have hp : 0 ≤ ∫ x, z x * laplacian hg n x ∂volumeMeasure hg :=
    integral_nonneg fun x => mul_nonneg (mul_nonneg (mul_nonneg (ha x) (ha x)) (hb x).1.le) (hΔ x)
  rw [he,neg_nonneg] at hp
  have hm : MemLp a 2 (volumeMeasure hg) :=
    (hη.continuous.mul (hg.continuous_differentialNorm (hn.of_le (by simp)))).memLp_of_hasCompactSupport
      (hk.mul_right (f' := hg.differentialNorm n))
  have hd : MemLp (hg.differentialNorm η) 2 (volumeMeasure hg) :=
    Green.LapseEnergy.test_mem hg ⟨η,hη,hk⟩
  have h := integral_mono hm.integrable_sq
    ((hd.integrable_sq.const_mul 4).add (hi.const_mul 2))
    (fun x => local_point hg hη hn x (ha x) (hb x))
  simp only [Pi.add_apply] at h
  rw [integral_add (hd.integrable_sq.const_mul 4) (hi.const_mul 2),
    integral_const_mul,integral_const_mul] at h
  have hle : (∫ x, a x ^ 2 ∂volumeMeasure hg) ≤ 4 *
      (∫ x, hg.differentialNorm η x ^ 2 ∂volumeMeasure hg) := by linarith only [hp,h]
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [Green.LogLapse.norm_sq_eq hm,mul_pow,Green.LogLapse.norm_sq_eq hd]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

end Curvature.ClassicalLapse.Kinetic
