import Curvature.Initial.ForcedStrip.VectorTrace

/-!
# Common smallness thresholds for the first angular estimates

Definition 49.21 (`st:x3-062:first-thresholds`).
Use specific witnesses for both suppliers. All four numbers and
their two minima are functions of the prescribed leaf constant.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstThresholds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (stripLp)
open Low (vectorSize)
open LapseMultipliers (p vector Action reciprocal)

def lap (CL : ℝ) := (2 * CL)⁻¹
def first (CL : ℝ) := min (lap CL) (2 * CL)⁻¹
def joint (CL : ℝ) := min (first CL) (VectorTrace.threshold CL)

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase}

theorem small (hc : 1 ≤ CL) (hε : ε ≤ first CL) : CL * ε ≤ 1/2 := by
  have hp := zero_lt_one.trans_le hc
  have hl := (le_min_iff.mp hε).2
  rw [← one_div,le_div_iff₀ (by positivity)] at hl
  linarith

theorem positive (hc : 1 ≤ CL) :
    lap CL ∈ Ioc (0:ℝ) 1 ∧ 0 < LapseMultipliers.constant CL ∧
    VectorTrace.threshold CL ∈ Ioc (0:ℝ) (2 * CL)⁻¹ ∧ 1 ≤ VectorTrace.constant CL ∧
    0 < first CL ∧ 0 < joint CL := by
  have hp := zero_lt_one.trans_le hc
  have hv := VectorTrace.constants hc
  have hl : 0 < lap CL := by unfold lap; positivity
  have hf : 0 < first CL := lt_min hl (by positivity)
  exact ⟨⟨hl,inv_le_one_of_one_le₀ (by linarith)⟩,
    by unfold LapseMultipliers.constant; positivity,hv.1,hv.2,hf,lt_min hf hv.1.1⟩

theorem lapse (H : Datum τ CL ε g k F) (hε : ε ≤ lap CL) (w : Sphere) :
    stripLp F g w 2 (vectorSize g (p F g w)) +
      stripLp F g w 2 (F.vectorDLength g w (p F g w)) +
      F.traceNorm w (vector ∘ p F g w) ≤ ENNReal.ofReal (LapseMultipliers.constant CL * ε) ∧
      ∀ s ∈ times 2, ∀ j ∈ Icc (1:ℕ) 3, ∀ b : ℝ, |b| ≤ 1/2 →
        Nonempty (Action (LapseMultipliers.constant CL) b
          (fun y => (F.pullScalar w (reciprocal F g w j) s y : ℂ))) := by
  have hh := small H.ambient.constant (le_min hε hε : ε ≤ first CL)
  exact ⟨LapseMultipliers.trace_energy H w hh,
    fun _ hs _ hj _ hb => LapseMultipliers.action H w hh hs hj hb⟩

theorem graph (H : Datum τ CL ε g k F) (hε : ε ≤ joint CL) {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}
    (h : VectorTrace.Fields F g w V T B c ε) :
    VectorTrace.resultSize F g w V T c ≤
      ENNReal.ofReal (VectorTrace.constant CL) * VectorTrace.K F g w V T B c ε :=
  h.estimate H (le_min_iff.mp hε).2

end Curvature.Initial.ForcedStrip.FirstThresholds
