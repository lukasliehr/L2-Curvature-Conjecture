import Curvature.Green.LogLapse.Energy
import Curvature.Green.LogLapse.Restriction
import Curvature.Green.LogLapse.Weight
import Curvature.Green.LogLapse.Bochner.Regularize

/-!
# Second norms on the open chart region

Step 2 of `st:global-maximal:lapse-W2`. Finite volume and the fourth
norm give a second norm. The same calculation applies to the positive
regularization. All inverse estimates use the metric on this open set.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X volumeMeasure restrict_riemannian)
open Hilbert.ManifoldEnergy

def secondNormCost (C A : ℝ) : ℝ := Real.sqrt (2*C + A^2)

def massCost (C : ℝ) : ℝ := Real.sqrt 3 * C ^ 2 * C ^ (1/6:ℝ)

theorem massCost_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ massCost C := by
  unfold massCost
  positivity

private theorem from_square {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a q : Y → ℝ}
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hμ : μ univ ≤ ENNReal.ofReal C)
    (ha : Measurable a) (hq : Measurable q)
    (hv : eLpNorm q 2 μ ≤ ENNReal.ofReal A) (he : ∀ x, a x ^ 2 ≤ 2 + q x ^ 2) :
    eLpNorm a 2 μ ≤ ENNReal.ofReal (secondNormCost C A) := by
  letI : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  have hb := (IntegralBound.const (by norm_num : (0:ℝ) ≤ 2) hμ hC).add
    (IntegralBound.square hq.aestronglyMeasurable hA hv)
  have hi : Integrable (fun x => a x ^ 2) μ := by
    refine hb.integrable.mono' (ha.pow_const (2:ℕ)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he x
  exact norm_le_of_sq ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr hi)
    (by positivity) ((integral_mono hi hb.integrable he).trans hb.bound)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

structure LocalBounds (hg : IsRiemannian I g) (k : Tensor.Field X M 0 2) (w : M → ℝ)
    (U : Opens M) (A C : ℝ) : Prop where
  input : Input hg k A
  point : Pointwise hg k w
  volume : volumeMeasure hg U ≤ ENNReal.ofReal C
  sobolev : SobolevBound (restrict_riemannian hg U) C
  hessian : eLpNorm (P hg w) 2 ((volumeMeasure hg).restrict U) ≤ ENNReal.ofReal (energyCost A C)
  four : eLpNorm (z hg w) 4 ((volumeMeasure hg).restrict U) ^ 2 ≤ ENNReal.ofReal (energyCost A C)

namespace LocalBounds

variable {k : Tensor.Field X M 0 2} {w : M → ℝ} {U : Opens M}
    {A C : ℝ} (L : LocalBounds hg k w U A C)
local notation "ν" => volumeMeasure (restrict_riemannian hg U)

include L

theorem finite : ν univ ≤ ENNReal.ofReal C := (volume_restrict U hg).trans_le L.volume

theorem K_two : eLpNorm (K hg k ∘ Subtype.val) 2 ν ≤ ENNReal.ofReal (secondNormCost C A) := by
  rw [norm_open U hg]
  refine from_square L.sobolev.1 L.input.nonneg (by simpa using L.volume)
    (continuous_K hg L.input.regular).measurable L.point.smooth_V.continuous.measurable
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans L.input.second) ?_
  intro x
  change V hg k x ≤ _
  nlinarith only [sq_nonneg (V hg k x - 1)]

theorem f_two :
    eLpNorm (f hg w) 2 ((volumeMeasure hg).restrict U) ≤ ENNReal.ofReal (energyCost A C) := by
  have he := Sequence.extended_norm_square ((volumeMeasure hg).restrict U) 2 (z hg w)
  rw [show (2:ℝ≥0∞) * 2 = 4 by norm_num,← show f hg w = _ from funext L.point.sq] at he
  exact he.trans_le L.four

theorem z_two :
    eLpNorm (z hg w ∘ Subtype.val) 2 ν ≤ ENNReal.ofReal (secondNormCost C (energyCost A C)) := by
  rw [norm_open U hg]
  refine from_square L.sobolev.1 (energyCost_nonneg A C) (by simpa using L.volume)
    (continuous_z hg L.point.smooth_w).measurable L.point.smooth_f.continuous.measurable
    L.f_two ?_
  intro x
  rw [← L.point.sq]
  nlinarith only [sq_nonneg (f hg w x - 1)]

theorem u_two :
    eLpNorm (u hg w ∘ Subtype.val) 2 ν ≤ ENNReal.ofReal (secondNormCost C (energyCost A C)) := by
  rw [norm_open U hg]
  refine from_square L.sobolev.1 (energyCost_nonneg A C) (by simpa using L.volume)
    L.point.smooth_u.continuous.measurable L.point.smooth_f.continuous.measurable
    L.f_two ?_
  intro x
  rw [u_square]
  nlinarith only [sq_nonneg (f hg w x - 1)]

theorem dK_two : eLpNorm (dK hg k ∘ Subtype.val) 2 ν ≤ ENNReal.ofReal A := by
  rw [norm_open U hg]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans L.input.derivative

theorem R_two : eLpNorm (R hg ∘ Subtype.val) 2 ν ≤ ENNReal.ofReal A := by
  rw [norm_open U hg]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans L.input.ricci

theorem P_two : eLpNorm (P hg w ∘ Subtype.val) 2 ν ≤ ENNReal.ofReal (energyCost A C) :=
  (norm_open U hg _ _).trans_le L.hessian

variable [T2Space M]

theorem inverse_two {s : Source (restrict_riemannian hg U)} (hs : UnitSource s) :
    eLpNorm (inverse L.sobolev s).value 2 ν ≤ ENNReal.ofReal (massCost C) := by
  have h := (inverse_small_set L.sobolev hs EventuallyEq.rfl
    (L.finite.trans_lt ENNReal.ofReal_lt_top)).1
  rw [Measure.restrict_univ] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold massCost
  have hp := L.sobolev.1
  have hμ : 0 ≤ (ν).real univ := ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ
    (ENNReal.toReal_le_of_le_ofReal hp L.finite) (by norm_num)) (by positivity)

end LocalBounds

end Curvature.Green.LogLapse
