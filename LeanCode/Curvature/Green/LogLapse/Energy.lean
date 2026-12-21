import Curvature.Green.LogLapse.Energy.Integral
import Curvature.Green.LogLapse.Energy.Data
import Curvature.Green.LogLapse.Energy.Parts
import Curvature.Green.LogLapse.Bochner.Calculus

/-!
# Local Hessian and fourth norm of the logarithmic gradient

Step 1 of `st:global-maximal:lapse-W2`. Move the Laplacian onto the
fourth power of the outer cutoff. The square estimates apply on its
support and use only the volume of the larger chart region.
-/

open Filter MeasureTheory Set Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X volumeMeasure laplacian)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {k : Tensor.Field X M 0 2} {w b : M → ℝ} {U W : Opens M} {A C : ℝ}

private def error (hg : IsRiemannian I g) (b w : M → ℝ) (x : M) : ℝ :=
  b x ^ 4 * laplacian hg (f hg w) x - f hg w x * laplacian hg (fun y => b y ^ 4) x

private theorem tested (hb : Cutoff hg U W C b) (hw : Pointwise hg k w) :
    IntegralBound ((volumeMeasure hg).restrict W) (error hg b w) 0 := by
  have hc : HasCompactSupport (fun x => b x ^ 4) :=
    hb.compact.comp_left (g := fun r => r ^ 4) (by norm_num)
  have he := test_swap hg hw.smooth_f (hb.smooth.pow 4) hc
  refine ⟨he.1.restrict,?_⟩
  apply le_of_eq
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans he.2
  intro x hx
  have hz : b x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hb.support h))
  rw [error,laplacian_fourth hg hb.smooth,hz]
  norm_num

omit [T2Space M] in
private theorem cutoff_mem {q : M → ℝ} (hb : Cutoff hg U W C b) (hq : Continuous q) :
    MemLp (fun x => b x ^ 2 * q x) 2 ((volumeMeasure hg).restrict W) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  have hc : HasCompactSupport (fun x => b x ^ 2) :=
    hb.compact.comp_left (g := fun r => r ^ 2) (by norm_num)
  exact (((hb.smooth.continuous.pow 2).mul hq).memLp_of_hasCompactSupport
    (hc.mul_right (f' := q))).restrict _

omit [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
private theorem smaller_norm {q : M → ℝ} (hb : Cutoff hg U W C b) (hi : U ≤ W)
    (hU : MeasurableSet (U : Set M)) (μ : Measure M) :
    eLpNorm q 2 (μ.restrict U) ≤ eLpNorm (fun x => b x ^ 2 * q x) 2 (μ.restrict W) := by
  refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hi))
  refine (eLpNorm_congr_ae ?_).le
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [hb.one x hx,one_pow,one_mul]

theorem local_energy (h : Input hg k A) (hw : Pointwise hg k w)
    (hC : 0 ≤ C) (hvol : volumeMeasure hg W ≤ ENNReal.ofReal C)
    (hi : U ≤ W) (hb : Cutoff hg U W C b) :
    let μ := (volumeMeasure hg).restrict U
    eLpNorm (P hg w) 2 μ ≤ ENNReal.ofReal (energyCost A C) ∧
    eLpNorm (z hg w) 4 μ ^ 2 ≤ ENNReal.ofReal (energyCost A C) := by
  let μ := (volumeMeasure hg).restrict W
  have hμ : μ univ ≤ ENNReal.ofReal C := by simpa [μ] using hvol
  letI : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  have hb₁ := IntegralBound.square (μ := μ)
    (continuous_R hg).aestronglyMeasurable h.nonneg
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h.ricci)
  have hb₂ := IntegralBound.square (μ := μ)
    hw.smooth_V.continuous.aestronglyMeasurable h.nonneg
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h.second)
  have hb₃ := IntegralBound.square (μ := μ)
    (continuous_dK hg h.regular).aestronglyMeasurable h.nonneg
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h.derivative)
  have ha := energy_bound hC hμ hb₁ hb₂ hb₃ (cutoff_mem hb (continuous_P hg hw.smooth_w))
    (cutoff_mem hb hw.smooth_f.continuous) (tested hb hw) (fun x => by
      rw [error,laplacian_fourth hg hb.smooth]
      exact tested_lower (hb.bounds x) (hg.differentialNorm_nonneg b x) (hb.deriv x)
        (hb.laplace x) (hg.differentialNorm_nonneg w x) (show 0 ≤ K hg k x from Real.sqrt_nonneg _)
        (show 0 ≤ dK hg k x from Real.sqrt_nonneg _) (show 0 ≤ R hg x from Real.sqrt_nonneg _)
        (hw.sq x) (hw.lower x))
  refine ⟨(smaller_norm hb hi U.isOpen.measurableSet (volumeMeasure hg)).trans ha.1,?_⟩
  have he := Sequence.extended_norm_square ((volumeMeasure hg).restrict U) 2 (z hg w)
  rw [show (2:ℝ≥0∞) * 2 = 4 by norm_num,← show f hg w = _ from funext hw.sq] at he
  exact he.symm.trans_le ((smaller_norm hb hi U.isOpen.measurableSet (volumeMeasure hg)).trans ha.2)

end Curvature.Green.LogLapse
