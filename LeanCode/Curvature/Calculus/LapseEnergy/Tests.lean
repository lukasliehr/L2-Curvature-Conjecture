import Curvature.Green.Acceleration.Bounds
import Curvature.Green.Energy.Basic
import Curvature.Green.LogLapse.Energy.Integral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Compact smooth level tests for the classical lapse

For `st:fd013-1:classical-lapse-energy`, normalization at infinity
gives compactness of every positive level. Raising a differential,
measuring the cotangent norm and reading its coordinates in the
energy frame give the same length.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Green.LapseEnergy

open Harmonic (X volumeMeasure laplacian)
open Hilbert Hilbert.ManifoldEnergy
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {f n : M → ℝ} {ε : ℝ}

def Levels (f : M → ℝ) : Prop :=
  ∀ ε > 0, ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, f x ≤ ε

omit [ChartedSpace X M] in
theorem levels (h : Tendsto n (cocompact M) (𝓝 1)) :
    Levels (fun x => n x - 1) ∧ Levels (-n) ∧ Levels (fun x => 1 - n x) := by
  have H := (cocompact_iff _ _).mp h
  refine ⟨fun ε he => ?_,fun ε he => ?_,fun ε he => ?_⟩
  · obtain ⟨K,hK,hh⟩ := H ε he
    exact ⟨K,hK,fun x hx => (le_abs_self _).trans (hh x hx).le⟩
  · obtain ⟨K,hK,hh⟩ := H ε he
    exact ⟨K,hK,fun x hx => by rw [Pi.neg_apply]; linarith [(abs_lt.mp (hh x hx)).1]⟩
  · obtain ⟨K,hK,hh⟩ := H ε he
    exact ⟨K,hK,fun x hx => by linarith [(abs_lt.mp (hh x hx)).1]⟩

def trunc (ε : ℝ) (f : M → ℝ) := smoothPositivePart ε ε ∘ f
def weight (ε : ℝ) (f : M → ℝ) := deriv (smoothPositivePart ε ε) ∘ f

omit [TopologicalSpace M] [ChartedSpace X M] in
theorem weight_range (ε : ℝ) (f : M → ℝ) (x : M) : weight ε f x ∈ Icc (0:ℝ) 1 :=
  smoothPositivePart.deriv_range _ _ _

omit [TopologicalSpace M] [ChartedSpace X M] in
theorem weight_one (he : 0 < ε) {x : M} (hx : 2*ε ≤ f x) : weight ε f x = 1 :=
  smoothPositivePart.deriv_one he (by rwa [← two_mul])

omit [TopologicalSpace M] [ChartedSpace X M] in
theorem approx (he : 0 < ε) (x : M) (hx : 0 ≤ f x) :
    0 ≤ trunc ε f x ∧ trunc ε f x ≤ f x ∧ f x - trunc ε f x ≤ 2*ε := by
  obtain ⟨hl,hu,hd⟩ := smoothPositivePart.bounds he ε (f x)
  exact ⟨hl,hu.trans (max_le (sub_le_self _ he.le) hx),by
    change f x - smoothPositivePart _ _ _ ≤ _
    linarith only [hd,le_max_left (f x - ε) 0]⟩

theorem smooth_trunc (hf : ContMDiff I R ∞ f) (ε : ℝ) : ContMDiff I R ∞ (trunc ε f) :=
  (smoothPositivePart.smooth _ _).contMDiff.comp hf

theorem trunc_d (hf : ContMDiff I R ∞ f) (ε : ℝ) (x : M) :
    mvfderiv I (trunc ε f) x = weight ε f x • mvfderiv I f x :=
  ContinuousLinearMap.ext fun v => LogLapse.real_deriv hf x
    (((smoothPositivePart.smooth ε ε).differentiable (by simp) _).hasDerivAt) v

variable [T2Space M]

theorem trunc_mem (hf : ContMDiff I R ∞ f) (h : Levels f) (he : 0 < ε) :
    trunc ε f ∈ tests M := by
  obtain ⟨K,hK,hh⟩ := h ε he
  exact ⟨smooth_trunc hf _,HasCompactSupport.intro hK (fun x hx =>
    smoothPositivePart.zero_of_le he (hh x hx))⟩

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)

omit [T2Space M] in
theorem energy_length (f : M → ℝ) (x : M) :
    covectorLength g (mvfderiv I f) x = hg.differentialNorm f x :=
  (covectorLength_eq hg _ _).trans (Acceleration.length_eq hg f x)

omit [T2Space M] in
theorem norm_d (U : Ortho hg) (f : M → ℝ) (x : M) :
    ‖d hg U f x‖ = hg.differentialNorm f x :=
  (d_norm hg U f x).trans (Acceleration.length_eq hg f x)

omit [T2Space M] in
theorem trunc_frame (U : Ortho hg) (hf : ContMDiff I R ∞ f) (ε : ℝ) (x : M) :
    d hg U (trunc ε f) x = weight ε f x • d hg U f x := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  rw [d,d,gradient,gradient,trunc_d hf,map_smul,map_smul]

omit [T2Space M] in
theorem trunc_length (U : Ortho hg) (hf : ContMDiff I R ∞ f) (ε : ℝ) (x : M) :
    hg.differentialNorm (trunc ε f) x = weight ε f x * hg.differentialNorm f x := by
  rw [← norm_d hg U,← norm_d hg U f,trunc_frame hg U hf,norm_smul,
    Real.norm_of_nonneg (weight_range _ _ _).1]

omit [T2Space M] in
theorem frame_min (U : Ortho hg) (h : ∀ y, 0 ≤ f y) {x : M} (hx : f x = 0) :
    d hg U f x = 0 := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have ha : IsLocalMin (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    refine .of_forall fun y => ?_
    rw [Function.comp_apply,(extChartAt I x).left_inv (mem_extChartAt_source x),hx]
    exact h _
  have hm : mfderiv I R f x = 0 := by
    rw [mfderiv]
    split
    · simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
      exact ha.fderiv_eq_zero
    · rfl
  rw [d,gradient,mvfderiv,hm,ContinuousLinearMap.comp_zero,map_zero,map_zero]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem parts (hf : ContMDiff I R ∞ f) (h : Levels f) (he : 0 < ε) :
    Integrable (fun x => weight ε f x * hg.differentialNorm f x ^ 2) (volumeMeasure hg) ∧
    (∫ x, weight ε f x * hg.differentialNorm f x ^ 2 ∂volumeMeasure hg) =
      -(∫ x, trunc ε f x * laplacian hg f x ∂volumeMeasure hg) := by
  have hh (x : M) : weight ε f x * hg.differentialNorm f x ^ 2 =
      pair g (mvfderiv I f) (mvfderiv I (trunc ε f)) x := by
    rw [← energy_length hg,covectorLength_sq hg,pair,pair,trunc_d hf,map_smul,map_smul,smul_eq_mul]
  simp_rw [hh]
  obtain ⟨hi,he⟩ := MaximumPrinciple.parts hg hf ((test_univ _).mpr (trunc_mem hf h he))
  exact ⟨hi,by rw [he,neg_neg]⟩

theorem test_mem (z : tests M) :
    MemLp (hg.differentialNorm z.val) 2 (volumeMeasure hg) := by
  have he : hg.differentialNorm z.val =
      fun x => ‖differential hg (frame hg) z x‖ :=
    funext fun _ => (norm_d hg (frame hg) z.val _).symm
  rw [he]
  exact ((chain_tests hg (frame hg)).differential z).norm

theorem trunc_energy (hf : ContMDiff I R ∞ f) (h : Levels f) (he : 0 < ε) :
    (∫ x, hg.differentialNorm (trunc ε f) x ^ 2 ∂volumeMeasure hg) ≤
      ∫ x, weight ε f x * hg.differentialNorm f x ^ 2 ∂volumeMeasure hg := by
  let z : tests M := ⟨_,trunc_mem hf h he⟩
  have hz : MemLp (hg.differentialNorm (trunc ε f)) 2 (volumeMeasure hg) := test_mem hg z
  refine integral_mono hz.integrable_sq (parts hg hf h he).1 fun x => ?_
  rw [trunc_length hg (frame hg) hf,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_of_le_one_left (weight_range _ _ _).1 (weight_range _ _ _).2)
    (sq_nonneg _)

end Curvature.Green.LapseEnergy
