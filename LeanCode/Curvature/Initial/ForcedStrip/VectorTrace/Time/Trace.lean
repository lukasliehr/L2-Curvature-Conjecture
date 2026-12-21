import Curvature.Initial.ForcedStrip.VectorTrace.Time.Derivative

/-!
# Uniform half-order trace of the normal connection matrix

For the time estimate in `st:initial-angular:vector-trace-prop`, use
the full derivative bound and (P4) on a scalar entry. This controls
each leaf separately, even at either face.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Time
open Angular (Sphere)
open Parabolic.Graph (Field Ambient form_dot)
open Continuity (times dV)
open Low (symbols symbolLength)
open Sobolev (classicalGradient)
open LapseMultipliers (scalar scalar_length scalarSlot)
open Norms (stripLp leafH)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field}
    (h : Datum T CL ε g k F) (w : Sphere)
set_option maxHeartbeats 420000

include h

theorem measure_le {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (u : Ambient → E) :
    eLpNorm u p ((dV g).restrict (F.S w)) ≤ 8 * eLpNorm u p volume := by
  have hm : (dV g).restrict (F.S w) ≤ (8:ℝ≥0∞) • volume := by
    refine le_trans Measure.restrict_le_self ?_
    rw [dV,← withDensity_const]
    refine withDensity_mono (.of_forall fun x => ?_)
    have hd := (positive_matrix_bounds (h.ambient.data.metric_symm x)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
      (fun v => by rw [← form_dot]; exact h.ambient.elliptic x v)).2.1.2
    have hh : √(g x).det ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by norm_num)
  refine (eLpNorm_le_of_measure_le_smul hm).trans (mul_le_mul_left ?_ _)
  have he : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr hp)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 8) he).trans_eq
    (ENNReal.rpow_one _)

def slopeSize (g : Field) (x : Ambient) := ‖classicalGradient (symbols g) x‖

theorem symbol_bounds :
    stripLp F g w 2 (symbolLength g) ≤ 8 * ENNReal.ofReal (CL*ε) ∧
    stripLp F g w 4 (symbolLength g) ≤ 8 * ENNReal.ofReal (CL*ε) ∧
    stripLp F g w 2 (slopeSize g) ≤ 8 * ENNReal.ofReal (CL*ε) := by
  have he := h.low.connection w
  unfold Low.connectionSize at he
  have ha := le_self_add.trans he
  have hb := le_self_add.trans ha
  have hd := pow_le_pow_left₀ zero_le hb 2
  rw [Low.symbolH1,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero] at hd
  have hu := (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp (le_self_add.trans hd)
  have hv := (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp (le_add_self.trans hd)
  unfold stripLp symbolLength slopeSize
  simp only [eLpNorm_norm]
  exact ⟨(measure_le h w (by norm_num) _).trans (mul_le_mul_right hu _),
    (measure_le h w (by norm_num) _).trans (mul_le_mul_right (le_add_self.trans ha) _),
    (measure_le h w (by norm_num) _).trans (mul_le_mul_right hv _)⟩

theorem energy (hsmall : CL*ε ≤ 1/2) (i j : Fin 3) :
    F.energy g w (scalar ∘ entry F g w i j) ≤ 21792 * ENNReal.ofReal (CL*ε) := by
  let μ := (dV g).restrict (F.S w)
  let A := ENNReal.ofReal (CL*ε)
  let G := symbolLength g
  let P := slopeSize g
  let W := F.vectorDLength g w (F.N g w)
  let D := (2:ℝ) • W + (36:ℝ) • G
  let E := D * G + (12:ℝ) • P
  obtain ⟨hg,hg₄,hp⟩ := symbol_bounds h w
  have hc := (Volume.closed w F).measurableSet
  have hw := (LapseMultipliers.low h w).2.2.2.2.2
  have hW : AEStronglyMeasurable W μ :=
    (LapseMultipliers.full_continuous h ((h.inverse.joint_N h.ambient).restrict w)).aestronglyMeasurable hc
  have hG : AEStronglyMeasurable G μ := (symbols_smooth h).continuous.norm.aestronglyMeasurable
  have hP : AEStronglyMeasurable P μ :=
    (Sobolev.classicalGradient_continuous ((symbols_smooth h).of_le (by simp))).norm.aestronglyMeasurable
  have hD : AEStronglyMeasurable D μ := (hW.const_smul _).add (hG.const_smul _)
  have hd : eLpNorm D 4 μ ≤ 290*A := by
    refine (eLpNorm_add_le (hW.const_smul _) (hG.const_smul _) (by norm_num)).trans ?_
    simp only [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 36),ENNReal.ofReal_ofNat]
    exact (add_le_add (mul_le_mul_right hw 2) (mul_le_mul_right hg₄ 36)).trans_eq (by
      unfold A; ring)
  have hh : eLpNorm (D * G) 2 μ ≤ 2320*A := by
    haveI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    have h₁ : A ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hG hD).trans ?_
    exact (mul_le_mul' hd (hg₄.trans (mul_le_of_le_one_right zero_le h₁))).trans_eq (by ring)
  have he : eLpNorm E 2 μ ≤ 2416*A := by
    refine (eLpNorm_add_le (hD.mul hG) (hP.const_smul _) (by norm_num)).trans ?_
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 12),
      ENNReal.ofReal_ofNat]
    exact (add_le_add hh (mul_le_mul_right hp 12)).trans_eq (by unfold A; ring)
  have h₀ : F.tensorNorm g w 2 (scalar ∘ entry F g w i j) ≤ 48*A := by
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 6) (g := G) ?_ 2)
      ((mul_le_mul_right hg _).trans_eq (by unfold A; norm_num; ring))
    filter_upwards [ae_restrict_mem (μ := dV g) hc] with x hx
    rw [Phase.tensorLength,Function.comp_apply,scalar_length,Real.norm_eq_abs,abs_abs,
      Real.norm_of_nonneg (show 0 ≤ G x from norm_nonneg _)]
    exact entry_le h hx i j
  have h₁ : F.derivativeNorm g w (scalar ∘ entry F g w i j) ≤ 21744*A := by
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 9) (g := E) ?_ 2)
      ((mul_le_mul_right he _).trans_eq (by norm_num; ring))
    filter_upwards [ae_restrict_mem (μ := dV g) hc] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ F.tensorDLength g w (scalar ∘ entry F g w i j) x from
      Real.sqrt_nonneg _),Real.norm_eq_abs]
    refine (scalar_entry_deriv h hx i j).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (le_abs_self (E x)) (by norm_num : (0:ℝ) ≤ 9)))
    simp only [majorant,E,D,G,W,P,slopeSize,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    exact le_of_eq (by ring)
  exact (add_le_add h₀ h₁).trans_eq (by unfold A; ring)

theorem entry_trace (hsmall : CL*ε ≤ 1/2) (i j : Fin 3) {s : ℝ} (hs : s ∈ times 2) :
    leafH F w s (1/2) (entry F g w i j) ≤ ENNReal.ofReal CL * (21792 * ENNReal.ofReal (CL*ε)) := by
  have he := energy h w hsmall i j
  have ht := h.calculus.traces.trace w T.scalar _ ((entry_regular h w i j).post scalar.contDiff)
    (he.trans_lt (by finiteness))
  have hl : Norms.componentsH F w s (1/2) (Norms.components (scalar ∘ entry F g w i j)) ≤
      F.traceNorm w (scalar ∘ entry F g w i j) := le_iSup₂_of_le s hs le_rfl
  rw [Norms.componentsH,Fintype.sum_subsingleton _ scalarSlot] at hl
  exact hl.trans (ht.trans (mul_le_mul_right he _))

end Curvature.Initial.ForcedStrip.VectorTrace.Time
