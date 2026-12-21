import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Symbols

/-!
# Integrating the three groups of errors

For `st:initial-angular:vector-trace-prop`, use the time-uniform
fourth norm of the symbols and second form against each of the
two mixed fourth norms. The final derivative of the endomorphism
is part of K itself.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Bulk
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Low (symbolLength)
open Norms (timeMeasure leafLp stripLp mixedLp magnitude)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

def factor (F : Phase) (g : Field) (w : Sphere) :=
  symbolLength g + magnitude g (F.thetaArray g w)

include H

theorem factor_ae (hθ : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w)) :
    ∀ᵐ s ∂timeMeasure, leafLp F g w s 4 (factor F g w) ≤ 2 * ENNReal.ofReal (CL*ε) := by
  have he := H.low.connection w
  unfold Low.connectionSize at he
  have ha := le_add_self.trans he
  have ht := LapseMultipliers.ae_leaf (n := 4) (by simpa using low_theta H w :
    mixedLp F g w ⊤ (↑(4:ℕ)) (magnitude g (F.thetaArray g w)) ≤ ENNReal.ofReal (CL*ε))
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    ht] with s hs hθ'
  have hg : leafLp F g w s 4 (symbolLength g) ≤ ENNReal.ofReal (CL*ε) :=
    le_add_self.trans ((le_iSup₂_of_le s hs le_rfl).trans ha)
  rw [two_mul]
  exact (eLpNorm_add_le (pull_measurable (g := g) (F := F) (w := w)
    (symbols_continuous H).continuousOn hs) (pull_measurable hθ hs) (by norm_num)).trans
      (add_le_add hg (by simpa [leafLp] using hθ'))

theorem fields_bound (hsmall : CL*ε ≤ 1/2)
    (hθ : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w))
    (hT : ContinuousOn (magnitude g T) (F.S w)) (hB : ContinuousOn (magnitude g B) (F.S w)) :
    stripLp F g w 2 (factor F g w * (magnitude g T + magnitude g B)) ≤
      ENNReal.ofReal (4*CL) *
        (ENNReal.ofReal ε * (mixedLp F g w 2 4 (magnitude g T) +
          mixedLp F g w 2 4 (magnitude g B))) := by
  have hf : ContinuousOn (factor F g w) (F.S w) := (symbols_continuous H).continuousOn.add hθ
  have ha := factor_ae H hθ
  have hu := strip_product H hsmall hf hT (by finiteness) ha
  have hv := strip_product H hsmall hf hB (by finiteness) ha
  have hc := (Volume.closed w F).measurableSet
  rw [mul_add]
  refine (eLpNorm_add_le ((hf.mul hT).aestronglyMeasurable (μ := dV g) hc)
    ((hf.mul hB).aestronglyMeasurable (μ := dV g) hc)
    (by norm_num)).trans ((add_le_add hu hv).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant),ENNReal.ofReal_ofNat]
  ring

theorem estimate (hsmall : CL*ε ≤ 1/2) (h : Fields F g w V T B c ε)
    (hθ : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w))
    (hT : ContinuousOn (magnitude g T) (F.S w)) (hB : ContinuousOn (magnitude g B) (F.S w))
    (hd : ContinuousOn (F.tensorPLength g w B) (F.S w)) :
    stripLp F g w 2 (errorSize F g w V T B) ≤
      ENNReal.ofReal (408 * CL * cost CL) * D F g w V T B c ε +
      ENNReal.ofReal (4*CL) *
        (ENNReal.ofReal ε * (mixedLp F g w 2 4 (magnitude g T) +
          mixedLp F g w 2 4 (magnitude g B))) + D F g w V T B c ε := by
  have h₁ := (source_continuous H hθ).mul h.regular.smooth.continuousOn.norm
  have h₂ := ((symbols_continuous H).continuousOn.add hθ).mul (hT.add hB)
  have hc := (Volume.closed w F).measurableSet
  have hm := h₁.aestronglyMeasurable (μ := dV g) hc
  have hn := h₂.aestronglyMeasurable (μ := dV g) hc
  have he : stripLp F g w 2 (F.tensorPLength g w B) ≤ D F g w V T B c ε :=
    le_add_self.trans <| le_self_add.trans <| le_self_add.trans le_self_add
  exact (eLpNorm_add_le (hm.add hn) (hd.aestronglyMeasurable hc) (by norm_num)).trans
    (add_le_add ((eLpNorm_add_le hm hn (by norm_num)).trans
      (add_le_add (source_vector H hsmall h hθ) (fields_bound H hsmall hθ hT hB))) he)

omit H in
theorem theta_le (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1) :
    stripLp F g w 2 (fun x => magnitude g (F.thetaArray g w) x * magnitude g T x) ≤
      stripLp F g w 2 (errorSize F g w V T B) := by
  refine eLpNorm_mono fun x => ?_
  have hθ : 0 ≤ magnitude g (F.thetaArray g w) x := Norms.length_nonneg _ _
  have hT : 0 ≤ magnitude g T x := Norms.length_nonneg _ _
  have hB : 0 ≤ magnitude g B x := Norms.length_nonneg _ _
  have hG : 0 ≤ symbolLength g x := norm_nonneg _
  have hd : 0 ≤ F.tensorPLength g w B x := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hθ hT),Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  unfold errorSize
  exact (mul_le_mul (le_add_of_nonneg_left hG) (le_add_of_nonneg_right hB) hT
    (add_nonneg hG hθ)).trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right hd))

end Curvature.Initial.ForcedStrip.VectorTrace.Bulk
