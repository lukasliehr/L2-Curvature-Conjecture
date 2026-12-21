import Curvature.Sharp.Setting.Basic
import Curvature.Sobolev.ComplexTests
import Curvature.Sobolev.ThreeSmooth
import Curvature.Heat.WeakGradient.Cutoff

/-!
# Compact testing on a spatial slice

Lemma 23.18. Keep the two contributions from each derivative
together. The original weak equation accepts real tests, and its
complex extension is bilinear in the test and the function.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock
open Sobolev (Gradient axis HasWeakDeriv classicalGradient)
open Heat.Plane.Exhaustion (χ radius)
abbrev Vec := Gradient 2 ℂ
variable {v H L : X → ℂ} {g V : X → Vec} {d : ℝ}
    (hw : ∀ i, HasWeakDeriv volume ⊤ [axis i] v (fun x => g x i))
    (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L)

namespace Parts

private theorem integrable_test {w : X → ℂ} (hw : LocallyIntegrableOn w univ)
    (φ : 𝓓((⊤ : Opens X),ℂ)) : Integrable (fun x => φ x * w x) := by
  have hs : Function.support (fun x => φ x * w x) ⊆ tsupport φ := by
    refine Function.support_subset_iff'.mpr fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hh : Integrable w (volume.restrict (tsupport φ)) :=
    hw.integrableOn_compact_subset (subset_univ _) φ.hasCompactSupport
  exact hh.smul_of_top_right
    (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport _)

def test (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L) (n : ℕ) (i : Fin 2) :
    𝓓((⊤ : Opens X),ℂ) :=
  ⟨fun x => χ n x • (V x i * L x),
    (Heat.Plane.Exhaustion.smooth n).smul (((contDiff_piLp 2).mp hV i).mul hL),
    (Heat.Plane.Exhaustion.compact n).smul_right,subset_univ _⟩

theorem test_apply (n : ℕ) (i : Fin 2) (x : X) :
    test hV hL n i x = (χ n x : ℂ) * (V x i * L x) := Complex.real_smul

theorem derivative (n : ℕ) (i : Fin 2) (x : X) :
    Sobolev.testD [axis i] (test hV hL n i) x =
      (χ n x : ℂ) * (fderiv ℝ V x (axis i) i * L x + V x i * classicalGradient L x i) +
      (fderiv ℝ (χ n) x (axis i) : ℂ) * (V x i * L x) := by
  have hd := (Heat.Plane.Exhaustion.smooth n).differentiable (by simp) x
  have hu : DifferentiableAt ℝ (fun y => V y i) x :=
    ((contDiff_piLp 2).mp hV i).differentiable (by simp) x
  have hl := hL.differentiable (by simp) x
  let p := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) i
  have he : fderiv ℝ (fun y => V y i) x (axis i) = fderiv ℝ V x (axis i) i :=
    DFunLike.congr_fun (p.hasFDerivAt.comp x
      (hV.differentiable (by simp) x).hasFDerivAt).fderiv (axis i)
  rw [Sobolev.testD_cons,Sobolev.testD_nil]
  change fderiv ℝ (fun y => χ n y • (V y i * L y)) x (axis i) = _
  have hm : DifferentiableAt ℝ (fun y => V y i * L y) x := hu.mul hl
  rw [fderiv_fun_smul hd hm,fderiv_fun_mul hu hl]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,he,
    smul_eq_mul,Complex.real_smul]
  change _ = _ * (_ + _ * fderiv ℝ L x (axis i)) + _
  ring

def sumTest (v : X → ℂ) (g : X → Vec)
    (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L) (n : ℕ) (x : X) :=
  ∑ i : Fin 2, (test hV hL n i x * g x i +
    Sobolev.testD [axis i] (test hV hL n i) x * v x)

include hw
theorem test_integral (n : ℕ) :
    Integrable (sumTest v g hV hL n) ∧ (∫ x, sumTest v g hV hL n x) = 0 := by
  let φ := test hV hL n
  let D := fun i => Sobolev.testD [axis i] (φ i)
  have hi (i) := integrable_test (hw i).target (φ i)
  have hj (i) := integrable_test (hw i).source (D i)
  have hk (i : Fin 2) :
      Integrable (fun x => φ i x * g x i + D i x * v x) := (hi i).add (hj i)
  unfold sumTest
  refine ⟨integrable_finsetSum _ (fun i _ => hk i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hk i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he := (Sobolev.weakDeriv_iff_complex_tests (hw i).source (hw i).target).mp (hw i) (φ i)
  rw [List.length_singleton,pow_one,neg_smul,one_smul] at he
  rw [integral_add (hi i) (hj i)]
  exact (eq_neg_iff_add_eq_zero.mp he)

end Parts
end Curvature.Sharp.SingleBlock
