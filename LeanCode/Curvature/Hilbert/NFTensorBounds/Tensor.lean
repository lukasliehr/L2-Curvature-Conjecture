import Curvature.Hilbert.NFTensorBounds.Truncation
import Curvature.Optical.RegularizedLength.Scalar
import Curvature.Harmonic.TensorNorm

/-!
# Sixth and supremum estimates for arbitrary covariant rank

The regularized lengths are nonnegative, smooth, dominated in L²
by the original length, and have a common differential majorant.
The latter is the full tensor norm of the covariant derivative.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace NFTensorBounds
open ManifoldEnergy (SobolevBound tests d frame smooth chain_tests)
open Green.LapseEnergy (norm_d test_mem)
open Green.Acceleration (length_eq)
open EndProfile (speed standard standard_profile)
open DivCurl.Recovery.Kato (regularize limit)
open Tensor (Field RegularOn covariantDerivative smooth_covariantDerivative)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n : ℕ} {R₀ Λ S : ℝ} (A : ControlledEnds hg n R₀ Λ)
    (hS : SobolevBound hg S)
    {r : ℕ} {T : Field X M 0 r}
    (hT : RegularOn Initial.basis ∞ T univ)
local notation "D" => covariantDerivative Initial.basis hg.toSmoothMetric
local notation "μ" => volumeMeasure hg

include hT in
omit [T2Space M] in
theorem approximations (ht : hg.tensorL2 T < ⊤) :
    ∃ f : ℕ → M → ℝ, (∀ j, ContMDiff I ℝ₀ ∞ (f j)) ∧ (∀ j x, 0 ≤ f j x) ∧
      (∀ j, MemLp (f j) 2 μ) ∧ (∀ j x, hg.differentialNorm (f j) x ≤ hg.tensorNorm (D T x)) ∧
      ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (hg.tensorNorm (T x))) := by
  let L := fun x => hg.tensorNorm (T x)
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0 < ε j := by unfold ε; positivity
  have hn (x) : 0 ≤ L x := Real.sqrt_nonneg _
  have hs (j) : ContMDiff I ℝ₀ ∞ (regularize L (ε j)) :=
    Optical.RegularizedLength.smooth (hg.smooth_tensor_square hT.coarea) (he j)
  have hm : MemLp L 2 μ :=
    ⟨(continuousOn_univ.mp (hg.tensorNorm_regularOn hT)).aestronglyMeasurable,ht⟩
  have hh (j x) := DivCurl.Recovery.Kato.range (he j) (hn x)
  refine ⟨fun j => regularize L (ε j),hs,fun j x => (hh j x).1,?_,
    fun j => DivCurl.Recovery.Kato.derivative hg hT (he j),fun x => limit (hn x)⟩
  intro j
  exact hm.mono' (hs j).continuous.aestronglyMeasurable (.of_forall fun x =>
    (Real.norm_of_nonneg (hh j x).1).trans_le (hh j x).2)

include A hS hT

theorem six (h₀ : hg.tensorL2 T < ⊤) (h₁ : hg.tensorL2 (D T) < ⊤) :
    eLpNorm (fun x => hg.tensorNorm (T x)) 6 μ ≤ ENNReal.ofReal S * hg.tensorL2 (D T) := by
  obtain ⟨f,hf,hn,hm,hd,hl⟩ := approximations hT h₀
  have hD := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT
  have hG : MemLp (fun x => hg.tensorNorm (D T x)) 2 μ :=
    ⟨(continuousOn_univ.mp (hg.tensorNorm_regularOn hD)).aestronglyMeasurable,h₁⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j => (hf j).continuous.aestronglyMeasurable) _ (.of_forall hl)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall fun j => ?_).frequently)
  exact scalar_cutoff A hS standard_profile (hf j) (hn j) (hm j) hG (hd j)

theorem supremum (h₀ : hg.tensorL2 T < ⊤) (h₁ : hg.tensorL2 (D T) < ⊤)
    (h₂ : hg.tensorL2 (D (D T)) < ⊤) (x : M) :
    ENNReal.ofReal (hg.tensorNorm (T x)) ≤ ENNReal.ofReal S * hg.tensorL2 (D T) +
      ENNReal.ofReal (4 * S^2) * hg.tensorL2 (D (D T)) := by
  obtain ⟨f,hf,hn,hm,hd,hl⟩ := approximations hT h₀
  let G := fun x => hg.tensorNorm (D T x)
  have hD := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT
  have hG : MemLp G 2 μ :=
    ⟨(continuousOn_univ.mp (hg.tensorNorm_regularOn hD)).aestronglyMeasurable,h₁⟩
  have he : eLpNorm G 6 μ ≤ ENNReal.ofReal S * hg.tensorL2 (D (D T)) :=
    six A hS hD h₁ h₂
  have hG₆ : MemLp G 6 μ :=
    ⟨hG.1,he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂)⟩
  have hS₀ := hS.1
  have hb : (eLpNorm G 6 μ).toReal ≤ S * (hg.tensorL2 (D (D T))).toReal := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.ne) he
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS₀] at hh
  have ha (j) : (eLpNorm (f j) 6 μ).toReal ≤ S * (hg.tensorL2 (D T)).toReal := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁.ne)
      (scalar_cutoff A hS standard_profile (hf j) (hn j) (hm j) hG (hd j))
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS₀] at hh
  have hr : hg.tensorNorm (T x) ≤ S * (hg.tensorL2 (D T)).toReal +
      (4 * S^2) * (hg.tensorL2 (D (D T))).toReal := by
    refine le_of_tendsto' (hl x) fun j =>
      (pointwise A hS (hf j) (hn j) (hm j) hG (hd j) hG₆ x).trans ?_
    exact add_le_add (ha j) ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  have hh := ENNReal.ofReal_le_ofReal hr
  rwa [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hS₀,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal h₁.ne,ENNReal.ofReal_toReal h₂.ne] at hh

end NFTensorBounds
end Curvature.Hilbert
