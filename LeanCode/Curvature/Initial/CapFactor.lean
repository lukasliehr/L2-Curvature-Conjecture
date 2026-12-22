import Curvature.Initial.CapFactor.Arithmetic
import Curvature.Initial.CapFactor.Rate
import Curvature.Initial.CapFactor.Cases

/-!
# A transverse estimate for a cap output, `st:initial-dd:global-factor`
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

def cost (C₁ c C₀ K Cco cT : ℝ) :=
  √(4 * K * rateCost C₁ c C₀ K Cco / cT)

theorem cost_nonneg (C₁ c C₀ K Cco cT : ℝ) : 0 ≤ cost C₁ c C₀ K Cco cT :=
  Real.sqrt_nonneg _

namespace Data
variable (h : Data P s t b D E K Cco cT A) (f : s.inputs)
include h

theorem mem : MemLp (output P s b f) 2 volume :=
  ⟨(h.output_C1 f).continuous.aestronglyMeasurable,
    (h.low f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

theorem rate_mem : MemLp (rate P s b A f) 2 volume := by
  have hc := (h.output_C1 f).continuous_fderiv one_ne_zero
  exact ⟨(hc.clm_apply (tangent_smooth P s A).continuous).aestronglyMeasurable,
    (h.rate_bound f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

theorem estimate {w : Sphere} (hw : w ∈ t.cap) {F : ℝ → ℂ}
    (hF : Continuous F) (hB : ∃ K : ℝ, ∀ s, ‖F s‖ ≤ K) (hf : MemLp F 2 volume) :
    eLpNorm (fun x => F (P.G.u (x,w)) * output P s b f x) 2 volume ≤
      ENNReal.ofReal (cost P.C₁ P.caps.c P.caps.C₀ K Cco cT *
        √(P.caps.Λ * P.caps.scale / P.d) * D) * ‖f.val‖ₑ * eLpNorm F 2 volume := by
  obtain ⟨B,hB⟩ := hB
  have hd := mul_pos h.transverse P.d_pos
  have ht := Transverse.bound ((phase_smooth P w).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))
    (Dx_bound P w) ((tangent_smooth P s A).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))
    h.tangent_bound h.divergence hd (fun x => h.matrix.derivative x hw)
    hF hB hf (h.output_C1 f) (h.mem f) (h.rate_mem f)
  have hc := rateCost_pos P.C₁_ge P.caps.radius P.caps.C₀_pos h.one h.positive
  exact arithmetic h.transverse P.d_pos (zero_le_one.trans h.one) hc.le
    P.caps.Λ_pos.le P.caps.scale_pos.le (zero_le_one.trans h.size) ht
    (h.low f) (h.rate_bound f)

end Data

end Curvature.Initial.CapFactor
