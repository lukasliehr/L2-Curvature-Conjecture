import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Products
import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Slices
import Curvature.Initial.ForcedStrip.VectorTrace.Time.Trace

/-!
# The terms multiplying the undifferentiated vector

For `st:initial-angular:vector-trace-prop`, use the whole-space
symbol bounds and the bulk fourth norm of the second form. The
undifferentiated vector includes its incoming constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Bulk
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Low (symbols symbolLength)
open Norms (timeMeasure leafLp stripLp mixedLp magnitude)
open Time (slopeSize)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

def source (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :=
  slopeSize g x + symbolLength g x ^ 2 + symbolLength g x * magnitude g (F.thetaArray g w) x

include H

theorem symbols_continuous : Continuous (symbolLength g) :=
  (Time.symbols_smooth H).continuous.norm

theorem slope_continuous : Continuous (slopeSize g) :=
  (Sobolev.classicalGradient_continuous ((Time.symbols_smooth H).of_le (by simp))).norm

theorem source_continuous (hθ : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w)) :
    ContinuousOn (source F g w) (F.S w) :=
  ((slope_continuous H).continuousOn.add ((symbols_continuous H).continuousOn.pow 2)).add
    ((symbols_continuous H).continuousOn.mul hθ)

theorem low_theta (w : Sphere) :
    mixedLp F g w ⊤ 4 (magnitude g (F.thetaArray g w)) ≤ ENNReal.ofReal (CL*ε) :=
  le_add_self.trans (le_self_add.trans (H.low.theta w))

theorem source_bound (hsmall : CL*ε ≤ 1/2)
    (hθ : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w)) :
    stripLp F g w 2 (source F g w) ≤ 136 * ENNReal.ofReal (CL*ε) := by
  let μ := (dV g).restrict (F.S w)
  let A := ENNReal.ofReal (CL*ε)
  let G := symbolLength g
  let Z := magnitude g (F.thetaArray g w)
  have hc := (Volume.closed w F).measurableSet
  have hG : AEStronglyMeasurable G μ := (symbols_continuous H).aestronglyMeasurable
  have hZ : AEStronglyMeasurable Z μ := hθ.aestronglyMeasurable hc
  have hP : AEStronglyMeasurable (slopeSize g) μ := (slope_continuous H).aestronglyMeasurable
  obtain ⟨_,hg,hp⟩ := Time.symbol_bounds H w
  have hz : eLpNorm Z 4 μ ≤ 8*A := by
    simpa [Z,A,μ,stripLp] using LapseMultipliers.bulk H hsmall
      (show 0 < (4:ℕ) by decide) hθ
      (by simpa using low_theta H w : mixedLp F g w ⊤ (↑(4:ℕ)) Z ≤ A)
  have h₁ : A ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hmul {u : Ambient → ℝ} (hu : AEStronglyMeasurable u μ) (hb : eLpNorm u 4 μ ≤ 8*A) :
      eLpNorm (G * u) 2 μ ≤ 64*A := by
    haveI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hu hG).trans ?_
    exact (mul_le_mul' (hg.trans (mul_le_of_le_one_right zero_le h₁)) hb).trans_eq (by ring)
  have he : source F g w = slopeSize g + G * G + G * Z := by
    funext x
    simp only [source,Pi.add_apply,Pi.mul_apply,G,Z,sq]
  rw [he]
  refine (eLpNorm_add_le (hP.add (hG.mul hG)) (hG.mul hZ) (by norm_num)).trans ?_
  exact (add_le_add ((eLpNorm_add_le hP (hG.mul hG) (by norm_num)).trans
    (add_le_add hp (hmul hG hg))) (hmul hZ hz)).trans_eq (by unfold A; ring)

theorem vector_bound (h : Fields F g w V T B c ε) {x : Ambient} (hx : x ∈ F.S w) :
    ‖V x‖ₑ ≤ 3 * (ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c)) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis (V x)]
  refine (enorm_sum_le ..).trans ?_
  have hh (i : Fin 3) : ‖V x i • Sobolev.axis i‖ₑ = ‖V x i‖ₑ := by
    rw [← ofReal_norm,norm_smul,Sobolev.norm_axis,mul_one,ofReal_norm]
  simp_rw [hh]
  refine (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => value_bound H h.regular c i hx).trans_eq ?_
  simp

theorem source_vector (hsmall : CL*ε ≤ 1/2) (h : Fields F g w V T B c ε)
    (hθ : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w)) :
    stripLp F g w 2 (fun x => source F g w x * ‖V x‖) ≤
      ENNReal.ofReal (408 * CL * cost CL) * D F g w V T B c ε := by
  have hm := (source_continuous H hθ).aestronglyMeasurable
    (μ := dV g) (Volume.closed w F).measurableSet
  have hc : ENNReal.ofReal ε * (‖c‖ₑ + M F w V c) ≤ D F g w V T B c ε := by
    rw [mul_add,D]
    exact add_le_add_left ((mul_le_mul_right (le_self_add.trans le_self_add) _).trans
      le_add_self) _
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul''
    (c := 3 * (ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c))) 2 hm ?_)
    ((mul_le_mul' le_rfl (source_bound H hsmall hθ)).trans
      (le_trans ?_ (mul_le_mul_right hc _)))
  · filter_upwards [ae_restrict_mem (μ := dV g) (Volume.closed w F).measurableSet] with x hx
    rw [enorm_mul,enorm_norm,mul_comm]
    exact mul_le_mul_left (vector_bound H h hx) _
  · have hCL := zero_lt_one.trans_le H.ambient.constant
    rw [ENNReal.ofReal_mul (show 0 ≤ 408*CL by positivity),ENNReal.ofReal_mul hCL.le,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 408),ENNReal.ofReal_ofNat]
    exact le_of_eq (by ring)

end Curvature.Initial.ForcedStrip.VectorTrace.Bulk
