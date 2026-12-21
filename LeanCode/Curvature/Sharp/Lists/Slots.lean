import Curvature.Sharp.Lists.Combine
import Curvature.Sobolev.Compatibility

/-!
# Isometric injections of one component

The injections used to assemble a list are compatible with
time Lᵖ classes, Sobolev orders, physical Fourier blocks and
their extended time norms.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

namespace Lists

variable {η : Type*} [Fintype η] (c : η)
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {p q : ℝ≥0∞}
    {s r T : ℝ} (C : Cutoff)

def pinLp (μ : Measure A) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p μ →L[ℂ] Lp (EuclideanSpace ℂ η) p μ :=
  (pin c).compLpL p μ

theorem pinLp_ae [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    ⇑(pinLp c μ p f) =ᵐ[μ] fun x => pin c (f x) := (pin c).coeFn_compLpL f

theorem pinLp_norm [Fact (1 ≤ p)] (f : Lp ℂ p μ) (q : ℝ≥0∞) :
    eLpNorm (pinLp c μ p f) q μ = eLpNorm f q μ := by
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [pinLp_ae c f] with x hx
  rw [hx,norm_pin]

def pinH (r : ℝ) : H r ℂ →L[ℂ] H r (EuclideanSpace ℂ η) :=
  (Hs.store r 2 _).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    pinLp c volume 2 ∘L (Hs.store r 2 ℂ).toContinuousLinearEquiv.toContinuousLinearMap

theorem pinH_frequency (u : H r ℂ) :
    (pinH c r u).frequency =ᵐ[volume] fun ξ => pin c (u.frequency ξ) := by
  filter_upwards [pinLp_ae c u.stored] with ξ hξ
  change weight ξ ^ (-r) • pinLp c volume 2 u.stored ξ = pin c (weight ξ ^ (-r) • u.stored ξ)
  rw [hξ,← Complex.coe_smul,← Complex.coe_smul,map_smul]

theorem pinH_size (s : ℝ) (u : H r ℂ) :
    hSize s (pinH c r u).frequency = hSize s u.frequency := by
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [pinH_frequency c u] with ξ hξ
  rw [hξ,norm_smul,norm_smul,norm_pin]

theorem pinH_block (j : ℕ) (u : H r ℂ) :
    ‖block C j (pinH c r u)‖ₑ = ‖block C j u‖ₑ := by
  rw [block_norm,block_norm]
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [pinH_frequency c u] with ξ hξ
  rw [hξ,norm_smul,norm_smul,norm_pin]

def pinD (T : ℝ) : D T ℂ →L[ℂ] D T (EuclideanSpace ℂ η) := (pinH c (-2)).compLpL 1 (time T)

theorem pinD_ae (h : D T ℂ) :
    ⇑(pinD c T h) =ᵐ[time T] fun t => pinH c (-2) (h t) :=
  (pinH c (-2)).coeFn_compLpL (p := 1) (μ := time T) h

theorem pinD_block (q : ℝ≥0∞) (h : D T ℂ) (j : ℕ) :
    blockSize C q (pinD c T h) j = blockSize C q h j := by
  refine eLpNorm_congr_enorm_ae ?_
  filter_upwards [pinD_ae c h] with t ht
  rw [ht,pinH_block]

theorem pinD_size (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (h : D T ℂ) :
    besov C q s a (pinD c T h) = besov C q s a h := by
  simp only [besov,pinD_block]

end Lists
end Curvature.Sharp
