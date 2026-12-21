import Curvature.Initial.ForcedStrip.VectorTrace.Time.Correction

/-!
# Time derivatives on the graph

The time estimate of `st:initial-angular:vector-trace-prop`.
Apply (P2) separately to the three scalar remainders after bounding
the connection correction on the same closed interval. No incoming
condition or elliptic estimate is needed for this step.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp leafH mixedH componentsH mixedComponents)
open Phase (coordinate)
open Time (productCost productCost_nonneg)

namespace Time

theorem time_const (B : ℝ≥0∞) :
    eLpNorm (fun _ : ℝ => B) 2 timeMeasure = B * 2 := by
  have he : timeMeasure univ = (2:ℝ≥0∞) ^ (2:ℝ) := by
    rw [timeMeasure,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.rpow_two]
    norm_num
  rw [eLpNorm_const' _ (by norm_num) (by norm_num),enorm_eq_self,he,ENNReal.toReal_ofNat,
    one_div,ENNReal.rpow_rpow_inv two_ne_zero]

theorem time_add {u v : ℝ → ℝ≥0∞} {B : ℝ≥0∞} (hu : AEMeasurable u timeMeasure)
    (h : ∀ s ∈ times 2, u s ≤ v s + B) : timeLp 2 u ≤ timeLp 2 v + B*2 := by
  rw [timeLp,timeLp,if_pos hu]
  split_ifs with hv
  · have hc : AEStronglyMeasurable (fun _ : ℝ => B) timeMeasure := aestronglyMeasurable_const
    refine le_trans (eLpNorm_mono_enorm_ae ?_) ((eLpNorm_add_le hv.aestronglyMeasurable hc
      (by norm_num)).trans_eq (congrArg (_ + ·) (time_const B)))
    filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
      with s hs
    simpa only [enorm_eq_self,Pi.add_apply] using h s hs
  rw [top_add]
  exact le_top

theorem collect {L B X Y Z : ℝ≥0∞} (hZ : Z ≤ Y) :
    L * (X + 3 * (B * Y) * 2 + Z) ≤ L * (1 + 6*B) * (X + Y) := by
  refine (mul_le_mul_right (add_le_add_right hZ _) _).trans ?_
  calc
    _ ≤ L * (X + 3 * (B * Y) * 2 + Y) + 6 * L * B * X := le_self_add
    _ = _ := by ring

end Time

def timeCost (CL : ℝ) := CL * (1 + 6 * productCost CL)

theorem timeCost_one {CL : ℝ} (hCL : 1 ≤ CL) : 1 ≤ timeCost CL :=
  one_le_mul_of_one_le_of_one_le hCL
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (productCost_nonneg hCL)))

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient}

theorem time_bound (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hV : Regular (F.S w) V) (c : Ambient) (hM : M F w V c < ⊤)
    (hnormal : mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w V)) < ⊤) (i : Fin 3) :
    F.timeHalf w (coordinate (V - fun _ => c) i) ≤ ENNReal.ofReal (timeCost CL) *
      (mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w V)) +
        ENNReal.ofReal ε * (‖c‖ₑ + M F w V c)) := by
  let z := coordinate (V - fun _ => c) i
  have hz : Regular (F.S w) z := regular_component (regular_remainder hV c) i
  have hd : mixedH F w 2 2 z ≤ M F w V c :=
    (Finset.single_le_sum (f := fun j => mixedH F w 2 2 (coordinate (V - fun _ => c) j))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_self_add
  have hu := H.inverse.regular_nScalar H.ambient hz
  have he : mixedH F w 2 (1/2) (F.nScalar g w z) ≤
      mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w V)) +
        3 * (ENNReal.ofReal (productCost CL) * (ENNReal.ofReal ε * (‖c‖ₑ + M F w V c))) * 2 :=
    Time.time_add (Measurable.scalar_ae hu _) (fun _ hs => Time.normal_slice H hV c hsmall hM hs i)
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hb := productCost_nonneg H.ambient.constant
  refine (H.calculus.chart.estimate w z hz (he.trans_lt (by finiteness)) (hd.trans_lt hM)).trans ?_
  refine (mul_le_mul_right (add_le_add_left he _) _).trans ?_
  rw [timeCost,ENNReal.ofReal_mul hc.le,ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ENNReal.ofReal_ofNat]
  exact Time.collect (mul_le_mul_right (hd.trans le_add_self) _)

end Curvature.Initial.ForcedStrip.VectorTrace
