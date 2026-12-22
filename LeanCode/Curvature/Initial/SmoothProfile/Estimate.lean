import Curvature.Initial.PacketInput.Basic

/-!
# Scalar majorants in the two spatial measures and on a leaf

The input size is retained when multiplying two fourth-power
estimates. Each coefficient remains independent of that size.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.SmoothProfile

variable {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} {ε C D a : ℝ} {u v : X → ℝ}

structure Estimate (ε : ℝ) (μ : Measure X) (p : ℝ≥0∞) (u : X → ℝ) (C : ℝ) : Prop where
  size : ε ∈ Ioc (0:ℝ) 1
  one : 1 ≤ p
  coefficient : 0 ≤ C
  measurable : Measurable u
  bound : eLpNorm u p μ ≤ ENNReal.ofReal (C * ε)

namespace Estimate

theorem norm {f : X → E} (hε : ε ∈ Ioc (0:ℝ) 1) (hp : 1 ≤ p)
    (hc : 0 ≤ C) (hm : Measurable (fun x => ‖f x‖))
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal (C * ε)) :
    Estimate ε μ p (fun x => ‖f x‖) C :=
  ⟨hε,hp,hc,hm,by rwa [eLpNorm_norm]⟩

theorem add (hu : Estimate ε μ p u C) (hv : Estimate ε μ p v D) :
    Estimate ε μ p (fun x => u x + v x) (C+D) := by
  refine ⟨hu.size,hu.one,add_nonneg hu.coefficient hv.coefficient,hu.measurable.add hv.measurable,?_⟩
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg hu.coefficient hu.size.1.le)
    (mul_nonneg hv.coefficient hv.size.1.le)]
  exact (eLpNorm_add_le hu.measurable.aestronglyMeasurable hv.measurable.aestronglyMeasurable
    hu.one).trans (add_le_add hu.bound hv.bound)

theorem scale (hu : Estimate ε μ p u C) (ha : 0 ≤ a) :
    Estimate ε μ p (fun x => a * u x) (a*C) := by
  refine ⟨hu.size,hu.one,mul_nonneg ha hu.coefficient,measurable_const.mul hu.measurable,?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul ha]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
    rw [norm_mul,Real.norm_of_nonneg ha]) p).trans (mul_le_mul_right hu.bound _)

theorem mul (hu : Estimate ε μ 4 u C) (hv : Estimate ε μ 4 v D) :
    Estimate ε μ 2 (fun x => u x * v x) (C*D) := by
  refine ⟨hu.size,by norm_num,mul_nonneg hu.coefficient hv.coefficient,hu.measurable.mul hv.measurable,?_⟩
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hh : eLpNorm (u • v) 2 μ ≤ ENNReal.ofReal (C*ε) * ENNReal.ofReal (D*ε) :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      hv.measurable.aestronglyMeasurable hu.measurable.aestronglyMeasurable).trans
      (mul_le_mul' hu.bound hv.bound)
  rw [← ENNReal.ofReal_mul (mul_nonneg hu.coefficient hu.size.1.le),mul_mul_mul_comm] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hu.size.1.le hu.size.2) (mul_nonneg hu.coefficient hv.coefficient)))

theorem dominate (hu : Estimate ε μ p u C) {f : X → E} (h : ∀ x, ‖f x‖ ≤ u x) :
    eLpNorm f p μ ≤ ENNReal.ofReal (C * ε) :=
  (eLpNorm_mono_real h).trans hu.bound

theorem norm_mono (hu : Estimate ε μ p u C) {f : X → E}
    (hm : Measurable (fun x => ‖f x‖)) (h : ∀ x, ‖f x‖ ≤ u x) :
    Estimate ε μ p (fun x => ‖f x‖) C :=
  norm hu.size hu.one hu.coefficient hm (hu.dominate h)

theorem mono (hu : Estimate ε μ p u C) (h : C ≤ D) : Estimate ε μ p u D :=
  ⟨hu.size,hu.one,hu.coefficient.trans h,hu.measurable,
    hu.bound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hu.size.1.le))⟩

end Estimate
end Curvature.Initial.SmoothProfile
