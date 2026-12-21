import Curvature.Initial.ForcedStrip.LapseMultipliers.Continuity
import Curvature.Initial.ForcedStrip.LapseMultipliers.Derivative
import Curvature.Initial.ForcedStrip.LapseMultipliers.Bulk

/-!
# Energy and half-order trace of the lapse gradient

For `st:initial-angular:lapse-multipliers`, the low estimates first
give finite energy on the geometric strip. The trace then bounds
every leaf, including both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Norms (leafLp stripLp mixedLp)
open Low (vectorSize)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field}
    (h : Datum T CL ε g k F) (w : Sphere)
set_option maxHeartbeats 550000

def p (F : Phase) (g : Field) (w : Sphere) := F.dP g w (F.a g w)

include h

theorem low :
    mixedLp F g w ⊤ 2 (vectorSize g (F.gradScalar g w (F.a g w))) ≤ ENNReal.ofReal (CL*ε) ∧
    stripLp F g w 2 (F.vectorPLength g w (F.gradScalar g w (F.a g w))) ≤ ENNReal.ofReal (CL*ε) ∧
    stripLp F g w 2 (vectorSize g (F.vectorN g w (p F g w))) ≤ ENNReal.ofReal (CL*ε) ∧
    stripLp F g w 2 (vectorSize g (F.dP g w (F.q g w))) ≤ ENNReal.ofReal (CL*ε) ∧
    mixedLp F g w ⊤ 4 (F.q g w) ≤ ENNReal.ofReal (CL*ε) ∧
    stripLp F g w 4 (F.vectorDLength g w (F.N g w)) ≤ ENNReal.ofReal (CL*ε) := by
  have he := h.low.lapse w
  have hn := h.low.normal w
  unfold Low.lapseSize Low.spatialLapse at he
  unfold Low.normalSize at hn
  have h₁ := le_self_add.trans he
  have h₂ := le_self_add.trans h₁
  have h₃ := le_self_add.trans h₂
  have h₄ := le_self_add.trans h₃
  have h₅ := le_self_add.trans (le_self_add.trans h₄)
  exact ⟨le_add_self.trans h₅,le_add_self.trans h₄,le_add_self.trans h₃,
    le_add_self.trans h₂,le_add_self.trans h₁,le_add_self.trans (le_self_add.trans hn)⟩

theorem energy (hs : CL*ε ≤ 1/2) :
    stripLp F g w 2 (vectorSize g (p F g w)) +
      stripLp F g w 2 (F.vectorDLength g w (p F g w)) ≤ 29 * ENNReal.ofReal (CL*ε) := by
  let μ := (dV g).restrict (F.S w)
  let A := ENNReal.ofReal (CL*ε)
  let G := F.gradScalar g w (F.a g w)
  let U := F.vectorPLength g w G
  let V := vectorSize g (F.dP g w (F.q g w))
  let W := F.vectorDLength g w (F.N g w)
  let D := fun x => |F.q g w x|
  let Z := vectorSize g (F.vectorN g w (p F g w))
  obtain ⟨hg,hu,hz,hv,hq,hw⟩ := low h w
  have hc := (Volume.closed w F).measurableSet
  have hG := (h.inverse.joint_grad_a h.ambient).restrict w
  have hU : AEStronglyMeasurable U μ :=
    (tangent_continuous h hG).aestronglyMeasurable hc
  have hV : AEStronglyMeasurable V μ :=
    (dPq_continuous h (w := w)).aestronglyMeasurable hc
  have hW : AEStronglyMeasurable W μ :=
    (full_continuous h ((h.inverse.joint_N h.ambient).restrict w)).aestronglyMeasurable hc
  have hQ := ((h.inverse.joint_q h.ambient).restrict w).smooth.continuousOn
  have hD : AEStronglyMeasurable D μ := hQ.abs.aestronglyMeasurable hc
  have hZ : AEStronglyMeasurable Z μ :=
    (normal_continuous h ((h.inverse.joint_dP_a h.ambient).restrict w)).aestronglyMeasurable hc
  have hp : stripLp F g w 2 (vectorSize g (p F g w)) ≤ 8*A := by
    have hh : eLpNorm (vectorSize g G) 2 μ ≤ 8*A := by
      simpa [stripLp,μ,G] using bulk h hs (show 0 < (2:ℕ) by decide) (size_continuous h hG.smooth.continuousOn)
        (by simpa using hg : mixedLp F g w ⊤ (↑(2:ℕ)) (vectorSize g G) ≤ A)
    refine le_trans (eLpNorm_mono_ae ?_) hh
    filter_upwards [ae_restrict_mem (μ := dV g) hc] with x hx
    simp only [vectorSize,Real.norm_of_nonneg (show 0 ≤ Continuity.length _ _ from
      Real.sqrt_nonneg _)]
    exact projection_le h hx _
  have hd : eLpNorm D 4 μ ≤ 8*A := by
    have hh := bulk h hs (show 0 < (4:ℕ) by decide) hQ
      (by simpa using hq : mixedLp F g w ⊤ (↑(4:ℕ)) (F.q g w) ≤ A)
    simpa [stripLp,μ,D,← Real.norm_eq_abs] using hh
  have hm : eLpNorm (D * W) 2 μ ≤ 8*A := by
    haveI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hW hD).trans ?_
    have h₁ : A ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    exact (mul_le_mul' hd (hw.trans h₁)).trans_eq (mul_one _)
  have he : eLpNorm (F.vectorDLength g w (p F g w)) 2 μ ≤
      eLpNorm ((2:ℝ) • (U + V + D * W) + Z) 2 μ := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem (μ := dV g) hc] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ F.vectorDLength g w (p F g w) x from
      Real.sqrt_nonneg _),Real.norm_eq_abs]
    exact (pointwise h hx).trans (le_abs_self _)
  have hb : eLpNorm (U + V + D * W) 2 μ ≤ A + A + 8*A :=
    (eLpNorm_add_le (hU.add hV) (hD.mul hW) (by norm_num)).trans
      (add_le_add ((eLpNorm_add_le hU hV (by norm_num)).trans (add_le_add hu hv)) hm)
  refine (add_le_add hp (he.trans ((eLpNorm_add_le
    (((hU.add hV).add (hD.mul hW)).const_smul (2:ℝ)) hZ (by norm_num)).trans
      (add_le_add ?_ hz)))).trans_eq (show 8*A + (2*(A+A+8*A)+A) = 29*A by ring)
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hb _

theorem trace_bound (hs : CL*ε ≤ 1/2) :
    F.traceNorm w (vector ∘ p F g w) ≤ ENNReal.ofReal CL * (29 * ENNReal.ofReal (CL*ε)) := by
  have hp : Regular (F.S w) (p F g w) := (h.inverse.joint_dP_a h.ambient).restrict w
  have he := (vector_energy h.ambient.data.positive hp).trans_le (energy h w hs)
  exact (h.calculus.traces.trace w T.vector _ (hp.post vector.contDiff)
    (he.trans_lt (by finiteness))).trans (mul_le_mul_right he _)

end Curvature.Initial.ForcedStrip.LapseMultipliers
