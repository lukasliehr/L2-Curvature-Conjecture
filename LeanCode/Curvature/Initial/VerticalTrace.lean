import Curvature.Initial.VerticalTrace.Fourier
import Curvature.Initial.VerticalTrace.Product

/-!
# Vertical trace on a single graph

Lemma `st:fd089-2:traces`. Use the actual induced areas from the graph
datum for every level and direction. Both array conventions give the
same estimate with the unitary Fourier H¹ norm.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere Space)
open Parabolic.Graph (Field Plane point pointMap)
open Sobolev (classicalGradient Gradient)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {w : Sphere}

namespace GraphData

open DiagonalCaps (H1real H1complex)
open VerticalTrace (real_energy complex_energy)

variable (d : GraphData g u) (w : Sphere) (s : ℝ)

theorem trace_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Space → E} (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    MemLp (fun x => F x.val) 2 (d.area w s) := by
  have hm := hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  have he := (d.trace_product w s hf hk).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
    (Sobolev.classicalGradient_memLp hf hk 2).2)
  exact ⟨(hf.continuous.comp continuous_subtype_val).aestronglyMeasurable,
    (ENNReal.pow_lt_top_iff.mp he).resolve_right (by decide)⟩

private theorem gradient_le {H A G : ℝ≥0∞} (he : H ^ 2 = A ^ 2 + G ^ 2) : G ≤ H := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [he]
  exact le_add_left le_rfl

private theorem half_power {x y z : ℝ≥0∞} (h : x^2 ≤ ENNReal.ofReal (2*√5) * y * z) :
    x ≤ ENNReal.ofReal (√(2*√5)) * y^(1/2:ℝ) * z^(1/2:ℝ) := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,← ENNReal.ofReal_pow (by positivity),Real.sq_sqrt (by positivity),
    ← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast,
    show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one]
  exact h

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Space → E}

theorem trace_real (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    eLpNorm (fun x => F x.val) 2 (d.area w s)^2 ≤ ENNReal.ofReal (2*√5) *
      eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume ∧
    ENNReal.ofReal (2*√5) * eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume ≤
      ENNReal.ofReal (2*√5) * eLpNorm F 2 volume * H1real F :=
  ⟨d.trace_product w s hf hk,mul_le_mul_right (gradient_le (real_energy hf hk)) _⟩

theorem trace_sup_real (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    (⨆ w, d.M w 2 F) ≤ ENNReal.ofReal (√(2*√5)) *
      (eLpNorm F 2 volume)^(1/2:ℝ) * H1real F^(1/2:ℝ) := by
  refine iSup_le fun w => iSup_le fun s => half_power ?_
  exact (d.trace_real w s hf hk).1.trans (d.trace_real w s hf hk).2

end Real

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Space → E}
attribute [local instance 50] InnerProductSpace.complexToReal

theorem trace_complex (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    eLpNorm (fun x => F x.val) 2 (d.area w s)^2 ≤ ENNReal.ofReal (2*√5) *
      eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume ∧
    ENNReal.ofReal (2*√5) * eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume ≤
      ENNReal.ofReal (2*√5) * eLpNorm F 2 volume * H1complex F :=
  ⟨d.trace_product w s hf hk,mul_le_mul_right (gradient_le (complex_energy hf hk)) _⟩

theorem trace_sup_complex (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    (⨆ w, d.M w 2 F) ≤ ENNReal.ofReal (√(2*√5)) *
      (eLpNorm F 2 volume)^(1/2:ℝ) * H1complex F^(1/2:ℝ) := by
  refine iSup_le fun w => iSup_le fun s => half_power ?_
  exact (d.trace_complex w s hf hk).1.trans (d.trace_complex w s hf hk).2

end Complex
end GraphData
end Curvature.Initial.Bounds
