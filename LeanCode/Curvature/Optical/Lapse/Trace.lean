import Curvature.Optical.Lapse.Trace.Plane
import Curvature.Optical.Lapse.Trace.Tensors

/-!
# Transverse integration of tensor powers

Lemma 75.9 (`st:first-optical:connection-lapse:trace`). The
same constant controls every section. The real form of each finite
power inequality follows from the extended one. A global product
diffeomorphism ℝ × ℝ² → Σ is written as e ∘ split.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Lapse
open Harmonic (X volumeMeasure)
open SpatialCap (Comparable)
local notation "S" => 𝓘(ℝ,X)
variable {M E : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : BilinearField S M} (hg : IsRiemannian S g) {x : M}
    {d : ℕ} {F : Tensor.Field X M 0 d}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ X}
    {K m p : ℝ} (e : X ≃ₘ^∞⟮S,S⟯ M)
    (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x))
    (hm : 2 ≤ m) (hp : 1 < p)

private theorem power {Y V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] (f : Y → V) (μ : Measure Y) (hm : 0 < m) :
    eLpNorm f (ENNReal.ofReal m) μ ^ m = ∫⁻ y, ‖f y‖ₑ ^ m ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hm.le,lintegral_rpow_enorm_eq_rpow_eLpNorm' hm]

include hK hc hm hp

theorem trace_tensor (hF : Tensor.RegularOn b 1 F univ)
    (hi : MemLp (fun x => hg.tensorNorm (F x))
      (ENNReal.ofReal ((m-1)*(p/(p-1)))) (volumeMeasure hg))
    (hd : MemLp (fun x => hg.tensorNorm (Tensor.covariantDerivative b hg.toSmoothMetric F x))
      (ENNReal.ofReal p) (volumeMeasure hg)) :
    (⨆ v, eLpNorm (fun x => hg.tensorNorm (F x)) (ENNReal.ofReal m) (ChartData.area hg e v) ^ m) ≤
      ENNReal.ofReal m * ENNReal.ofReal K ^ 3 *
        eLpNorm (fun x => hg.tensorNorm (F x)) (ENNReal.ofReal ((m-1)*(p/(p-1))))
          (volumeMeasure hg) ^ (m-1) *
        eLpNorm (fun x => hg.tensorNorm (Tensor.covariantDerivative b hg.toSmoothMetric F x))
          (ENNReal.ofReal p) (volumeMeasure hg) := by
  refine iSup_le fun v => ?_
  rw [power _ _ (by linarith : 0 < m)]
  exact tensor_trace hg e hK hc hF hm hp hi hd v

theorem trace_array {f : M → E} (hf : ContMDiff S 𝓘(ℝ,E) 1 f)
    (hi : MemLp f (ENNReal.ofReal ((m-1)*(p/(p-1)))) (volumeMeasure hg))
    (hd : MemLp (derivativeLength hg f) (ENNReal.ofReal p) (volumeMeasure hg)) :
    (⨆ v, eLpNorm f (ENNReal.ofReal m) (ChartData.area hg e v) ^ m) ≤
      ENNReal.ofReal m * ENNReal.ofReal K ^ 3 *
        eLpNorm f (ENNReal.ofReal ((m-1)*(p/(p-1)))) (volumeMeasure hg) ^ (m-1) *
        eLpNorm (derivativeLength hg f) (ENNReal.ofReal p) (volumeMeasure hg) := by
  refine iSup_le fun v => ?_
  rw [power _ _ (by linarith : 0 < m)]
  exact manifold_array_trace hg e hK hc hf hm hp hi hd v

end Curvature.Optical.Lapse
