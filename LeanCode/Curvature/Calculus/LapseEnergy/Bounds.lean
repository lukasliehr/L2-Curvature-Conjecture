import Curvature.Calculus.LapseEnergy.Order

/-!
# Uniform tests of the complementary lapse

For `st:fd013-1:classical-lapse-energy` the integral against Vn
lies between zero and the L¹ norm of V. The test derivative agrees
with the actual differential on the closed upper level, including
its rim.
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
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n V : M → ℝ} {S ε : ℝ}

def w (n : M → ℝ) (x : M) := 1 - n x

structure Data (hg : IsRiemannian I g) (n V : M → ℝ) : Prop where
  smooth : ContMDiff I R ∞ n
  integrable : Integrable V (volumeMeasure hg)
  nonneg : ∀ x, 0 ≤ V x
  equation : ∀ x, laplacian hg n x = V x * n x
  range : ∀ x, n x ∈ Icc (0:ℝ) 1
  levels : Levels (w n)

namespace Data

variable (H : Data hg n V)
include H

omit [T2Space M] in
theorem smooth_w : ContMDiff I R ∞ (w n) := contMDiff_const.sub H.smooth

omit [T2Space M] in
theorem range_w (x : M) : w n x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (H.range x).2,sub_le_self _ (H.range x).1⟩

omit [T2Space M] in
theorem V_norm :
    (eLpNorm V 1 (volumeMeasure hg)).toReal = ∫ x, V x ∂volumeMeasure hg := by
  rw [eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm H.integrable.1]
  exact integral_congr_ae (.of_forall fun x => Real.norm_of_nonneg (H.nonneg x))

omit H in
def levelTest (H : Data hg n V) (he : 0 < ε) : tests M :=
  ⟨trunc ε (w n),trunc_mem H.smooth_w H.levels he⟩

theorem test_range (he : 0 < ε) (x : M) :
    (H.levelTest he).val x ∈ Icc (0:ℝ) (w n x) :=
  ⟨(approx he x (H.range_w x).1).1,(approx he x (H.range_w x).1).2.1⟩

omit [T2Space M] in
theorem majorant {z : M → ℝ} (hz : ∀ x, z x ∈ Icc (0:ℝ) 1) (x : M) :
    ‖V x * n x * z x‖ ≤ V x := by
  have hn := mul_nonneg (H.nonneg x) (H.range x).1
  rw [Real.norm_of_nonneg (mul_nonneg hn (hz x).1)]
  exact (mul_le_of_le_one_right hn (hz x).2).trans (mul_le_of_le_one_right (H.nonneg x) (H.range x).2)

omit [T2Space M] in
theorem product {z : M → ℝ} (hc : Continuous z) (hz : ∀ x, z x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => V x * n x * z x) (volumeMeasure hg) :=
  H.integrable.mono' ((H.integrable.1.mul H.smooth.continuous.aestronglyMeasurable).mul
    hc.aestronglyMeasurable) (.of_forall (H.majorant hz))

theorem test_unit (he : 0 < ε) (x : M) :
    (H.levelTest he).val x ∈ Icc (0:ℝ) 1 :=
  ⟨(H.test_range he x).1,(H.test_range he x).2.trans (H.range_w x).2⟩

theorem identity (he : 0 < ε) :
    (∫ x, weight ε (w n) x * hg.differentialNorm (w n) x ^ 2 ∂volumeMeasure hg) =
      ∫ x, V x * n x * (H.levelTest he).val x ∂volumeMeasure hg := by
  rw [(parts hg H.smooth_w H.levels he).2,← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change -(trunc ε (w n) x * laplacian hg (fun x => 1-n x) x) =
    V x * n x * trunc ε (w n) x
  rw [complement_laplacian hg H.smooth,H.equation,mul_neg,neg_neg,mul_comm]

theorem weighted (he : 0 < ε) :
    (∫ x, weight ε (w n) x * hg.differentialNorm (w n) x ^ 2 ∂volumeMeasure hg) ≤
      (eLpNorm V 1 (volumeMeasure hg)).toReal := by
  rw [H.identity he,H.V_norm]
  exact integral_mono (H.product (Hilbert.ManifoldEnergy.smooth (H.levelTest he)).continuous (H.test_unit he))
    H.integrable fun x => (Real.le_norm_self _).trans (H.majorant (H.test_unit he) x)

theorem above (he : 0 < ε) :
    (∫ x in {x | 2*ε ≤ w n x}, hg.differentialNorm (w n) x ^ 2 ∂volumeMeasure hg) ≤
      (eLpNorm V 1 (volumeMeasure hg)).toReal := by
  have hm := measurableSet_le (measurable_const (a := 2*ε)) H.smooth_w.continuous.measurable
  have h := (parts hg H.smooth_w H.levels he).1
  refine le_trans ?_ ((setIntegral_le_integral (s := {x | 2*ε ≤ w n x}) h
    (.of_forall fun x => mul_nonneg (weight_range _ _ x).1 (sq_nonneg _))).trans (H.weighted he))
  refine (setIntegral_congr_fun hm (fun x hx => ?_)).le
  rw [weight_one he hx,one_mul]

theorem test_square (he : 0 < ε) :
    (eLpNorm (hg.differentialNorm (H.levelTest he).val) 2 (volumeMeasure hg)).toReal ^ 2 ≤
      (eLpNorm V 1 (volumeMeasure hg)).toReal := by
  rw [← ENNReal.toReal_pow,LogLapse.norm_sq_eq (test_mem hg (H.levelTest he)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
  exact (trunc_energy hg H.smooth_w H.levels he).trans (H.weighted he)

theorem test_uniform (he : 0 < ε) :
    eLpNorm (hg.differentialNorm (H.levelTest he).val) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (√(eLpNorm V 1 (volumeMeasure hg)).toReal) :=
  LogLapse.norm_le_of_sq (test_mem hg (H.levelTest he)) ENNReal.toReal_nonneg
    ((trunc_energy hg H.smooth_w H.levels he).trans (H.weighted he))

end Data
end Curvature.Green.LapseEnergy
