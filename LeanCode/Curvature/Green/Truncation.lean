import Curvature.Green.Inverse
import Curvature.Green.Truncation.Dyadic
import Curvature.Green.Truncation.Lengths

/-!
# Truncation estimates for the Green inverse

`st:green:truncation-bounds` (part03.tex, lines 3069–3170).
The sign, energy, level and small-set estimates are in the imported
modules. Apply the dyadic inequality to the squared norm of a smooth
compactly supported section, using the given metric connection.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x}
local notation "T" => (fun x : M => TangentSpace I x)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    {S : ℝ} (h : SobolevBound hg S) {f : Source hg} (hf : UnitSource f)
    {U : M → ℝ} (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U)
    (hZ : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,B)) ∞ (T% Z))
    (hk : HasCompactSupport (fun x => ‖Z x‖))

include hf hu hZ hk

omit [ContMDiffVectorBundle ∞ B V I] in
theorem inverse_weight_of_metricity
    (hm : ∀ x : M, ∀ v : TangentSpace I x,
      mvfderiv I (sectionSquare Z) x v = 2 * ⟪D Z x v,Z x⟫) :
    eLpNorm (fun x => U x * ‖Z x‖) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (16 / Real.sqrt 3 * S ^ 3) *
        eLpNorm (derivativeLength hg D Z) 2 (volumeMeasure hg) := by
  have he : sectionSquare Z = fun x => ‖Z x‖ ^ 2 := funext fun _ =>
    real_inner_self_eq_norm_sq _
  have ht : HasCompactSupport (sectionSquare Z) := by
    rw [he]
    exact hk.comp_left (g := fun r => r ^ 2) (by norm_num)
  let t : tests M := ⟨sectionSquare Z,sectionSquare_smooth hZ,ht⟩
  have hv : ⇑(Energy.test h t).value =ᵐ[volumeMeasure hg] fun x => ‖Z x‖ ^ 2 :=
    (Energy.test_value h t).trans (EventuallyEq.of_eq he)
  refine scalar_weight h hf hu (Energy.test h t) hv (fun _ => norm_nonneg _)
    (section_length_continuous hZ).measurable ?_
  filter_upwards [EnergySpace.test_differential_ae (data hg (frame hg) h) t] with x hx
  change (Energy.test h t).differential x = _ at hx
  rw [hx]
  exact square_bound hg hm x

theorem inverse_weight [FiniteDimensional ℝ B] (hd : Current.SmoothConnection D)
    (hm : D.IsMetricCompatible) :
    MemLp (derivativeLength hg D Z) 2 (volumeMeasure hg) ∧
    MemLp (fun x => U x * ‖Z x‖) 2 (volumeMeasure hg) ∧
    (eLpNorm (fun x => U x * ‖Z x‖) 2 (volumeMeasure hg)).toReal ≤
      16 / Real.sqrt 3 * S ^ 3 * (eLpNorm (derivativeLength hg D Z) 2 (volumeMeasure hg)).toReal := by
  have hs := h.1
  have hi := derivativeLength_mem hZ hg hd hk
  have hb := inverse_weight_of_metricity h hf hu hZ hk (sectionSquare_deriv hm hZ)
  have ht := ENNReal.mul_lt_top (a := ENNReal.ofReal (16 / Real.sqrt 3 * S ^ 3))
    ENNReal.ofReal_lt_top hi.eLpNorm_lt_top
  have hm' : AEStronglyMeasurable U (volumeMeasure hg) := ((Lp.memLp _).ae_eq hu).1
  refine ⟨hi,⟨hm'.mul (section_length_continuous hZ).aestronglyMeasurable,hb.trans_lt ht⟩,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (show 0 ≤ 16 / Real.sqrt 3 * S ^ 3 by positivity)] using ENNReal.toReal_mono ht.ne hb

end Curvature.Green
