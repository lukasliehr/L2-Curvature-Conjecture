import Curvature.Calculus.LapseEnergy.Tests

/-!
# Pointwise order of the lapse

For `st:fd013-1:classical-lapse-energy`, the compact Sobolev
estimate rules out a nonzero test of zero energy. This avoids
assuming that the manifold is noncompact or that the lapse is
already positive.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Green.LapseEnergy

open Harmonic (X volumeMeasure laplacian)
open Hilbert Hilbert.ManifoldEnergy
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {f n V : M → ℝ} {S : ℝ}

theorem negative_laplacian (hg : IsRiemannian I g) (hf : ContMDiff I R ∞ f) (x : M) :
    laplacian hg (-f) x = -laplacian hg f x := by
  have he (y : M) (v : TangentSpace I y) :
      mvfderiv I (-f) y v = -1 * mvfderiv I f y v := by
    rw [mvfderiv_neg,neg_apply,neg_one_mul]
  have h := LogLapse.laplacian_chain hg hf.neg (contMDiff_const (c := (-1:ℝ))) hf he x
  simpa only [mvfderiv_const,zero_apply,zero_add,neg_one_mul] using! h

theorem complement_laplacian (hg : IsRiemannian I g) (hn : ContMDiff I R ∞ n) (x : M) :
    laplacian hg (fun x => 1 - n x) x = -laplacian hg n x := by
  have he : (fun x => (1:ℝ) - n x) = -(fun x => n x - 1) := by
    funext y
    simp
  rw [he,negative_laplacian hg (hn.sub contMDiff_const),Harmonic.laplacian_sub_const]

theorem complement_length (hg : IsRiemannian I g) (hn : ContMDiff I R ∞ n) :
    hg.differentialNorm (fun x => 1-n x) = hg.differentialNorm n := by
  funext x
  rw [← energy_length hg,← energy_length hg]
  simp only [covectorLength,mvfderiv_fun_sub mdifferentiableAt_const
    (hn.mdifferentiable (by simp) x),mvfderiv_const,zero_sub,neg_apply,map_neg,neg_neg]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hs : SobolevBound hg S)

include hs

omit [T2Space M] in
theorem test_sobolev (z : tests M) :
    (eLpNorm z.val 6 (volumeMeasure hg)).toReal ≤
      S * (eLpNorm (hg.differentialNorm z.val) 2 (volumeMeasure hg)).toReal := by
  rw [← funext (Acceleration.length_eq hg z.val)]
  exact hs.2 z

theorem test_zero (z : tests M)
    (h : (∫ x, hg.differentialNorm z.val x ^ 2 ∂volumeMeasure hg) ≤ 0) : z.val = 0 := by
  letI : (volumeMeasure hg).IsOpenPosMeasure :=
    ⟨fun U ho hn => ((volume_properties hg).2.2.2.1 U ho hn).ne'⟩
  have h₀ := LogLapse.norm_le_of_sq (test_mem hg z) le_rfl h
  rw [Real.sqrt_zero,ENNReal.ofReal_zero,nonpos_iff_eq_zero] at h₀
  have h₁ := test_sobolev hs z
  rw [h₀,ENNReal.toReal_zero,mul_zero] at h₁
  have hm := (chain_tests hg (frame hg)).value z
  have he := ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h₁ ENNReal.toReal_nonneg)).resolve_right
    hm.2.ne
  exact Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff hm.1 (by norm_num)).mp he)
    (smooth z).continuous continuous_const

theorem maximum (hf : ContMDiff I R ∞ f) (h : Levels f)
    (hΔ : ∀ x, 0 < f x → 0 ≤ laplacian hg f x) (x : M) : f x ≤ 0 := by
  by_contra! hpos
  let ε := f x / 3
  have he : 0 < ε := by unfold ε; positivity
  let z : tests M := ⟨_,trunc_mem hf h he⟩
  have hh : (∫ y, hg.differentialNorm z.val y ^ 2 ∂volumeMeasure hg) ≤ 0 := by
    refine (trunc_energy hg hf h he).trans ?_
    rw [(parts hg hf h he).2,neg_nonpos]
    refine integral_nonneg fun y => ?_
    by_cases hle : f y ≤ ε
    · have h₀ : trunc ε f y = 0 := smoothPositivePart.zero_of_le he hle
      rw [h₀,zero_mul,Pi.zero_apply]
    · have hy := he.trans (not_le.mp hle)
      exact mul_nonneg (approx he y hy.le).1 (hΔ y hy)
  have heq : trunc ε f x = 0 := congrFun (test_zero hs z hh) x
  have ha := (approx he x hpos.le).2.2
  rw [heq] at ha
  unfold ε at ha
  linarith

theorem order (hn : ContMDiff I R ∞ n) (hv : ∀ x, 0 ≤ V x)
    (he : ∀ x, laplacian hg n x = V x * n x) (hl : Tendsto n (cocompact M) (𝓝 1)) :
    ∀ x, n x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hu,hd,_⟩ := levels hl
  intro x
  constructor
  · have hh := maximum hs hn.neg hd (by
      intro y hy
      change 0 ≤ laplacian hg (-n) y
      rw [negative_laplacian hg hn,he]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hv y) (neg_pos.mp hy).le)) x
    exact neg_nonpos.mp hh
  · exact sub_nonpos.mp (maximum hs (hn.sub contMDiff_const) hu (by
      intro y hy
      rw [Harmonic.laplacian_sub_const,he]
      exact mul_nonneg (hv y) (zero_le_one.trans (sub_pos.mp hy).le)) x)

end Curvature.Green.LapseEnergy
