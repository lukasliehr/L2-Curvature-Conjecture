import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Gradient
import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Tensor
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Normal
import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Symbols
import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Symbols
import Curvature.Initial.ForcedStrip.VectorTrace.Time

/-!
# Tangential covariant derivative and Cartesian derivatives

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). The
connection correction uses the full field, including its constant
incoming value. The scalar derivative estimates use only the
remainder in horizontal coordinates.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (form field)
open Continuity (frame times box length)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH)
open Low (symbolLength vectorSize)
open Sobolev (sum_coord_axis axis)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

open Elliptic (norm_le_length length_le_norm leaf_length scalar_tangent_le)

namespace Mixed

def correction (g : Field) (V : Ambient → Ambient) (x : Ambient) :=
  symbolLength g x * ‖V x‖

variable (H : Datum τ CL ε g k F) (hV : Regular (F.S w) V)
include H hV

theorem scalar_row (hx : x ∈ F.S w) (i : Fin 2) :
    ‖fderivWithin ℝ V (F.S w) x (F.leafFrame g w x i)‖ ≤ rows F g w V x := by
  let e := F.leafFrame g w x i
  let p := fderivWithin ℝ V (F.S w) x e
  have he : ‖p‖ ≤ ∑ j, |p j| := by
    conv_lhs => rw [← sum_coord_axis p]
    exact (norm_sum_le ..).trans_eq (by simp only [norm_smul,Sobolev.norm_axis,
      mul_one,Real.norm_eq_abs])
  refine he.trans ?_
  rw [rows,Finset.sum_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasFDerivWithinAt x
    (hV.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  have hh := scalar_tangent_le H hx e (F.frame_du w g H.inverse hx i) (coordinate V j)
  change |fderivWithin ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ V) (F.S w) x e| ≤ _ at hh
  rw [hd,leaf_length H hx i,mul_one] at hh
  exact hh

theorem covariant_row (hx : x ∈ F.S w) (i : Fin 2) :
    length (g x) (F.vectorD g w V x (F.leafFrame g w x i)) ≤
      108 * (rows F g w V x + correction g V x) := by
  let e := F.leafFrame g w x i
  have he := norm_le_length H.ambient x e
  rw [leaf_length H hx i,mul_one] at he
  have hc := (Errors.gamma_le H x e (V x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (mul_nonneg (by norm_num) (show 0 ≤ symbolLength g x from norm_nonneg _))) (norm_nonneg _))
  refine (length_le_norm H.ambient x _).trans ?_
  rw [Phase.vectorD]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
    (add_le_add (scalar_row H hV hx i) hc)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold correction
  linarith only [rows_nonneg F g w V x]

theorem vector_bound (hx : x ∈ F.S w) :
    F.vectorPLength g w V x ≤ 216 * (rows F g w V x + correction g V x) := by
  have hn := rows_nonneg F g w V x
  have hc : 0 ≤ correction g V x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Phase.vectorPLength]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (covariant_row H hV hx i) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  exact hh.trans (by nlinarith only [sq_nonneg (rows F g w V x + correction g V x)])

theorem correction_continuous : ContinuousOn (correction g V) (F.S w) :=
  (Bulk.symbols_continuous H).continuousOn.mul hV.smooth.continuousOn.norm

omit hV in
theorem correction_bound (hsmall : CL*ε ≤ 1/2) (h : Fields F g w V T B c ε) :
    mixedLp F g w 2 4 (correction g V) ≤
      6 * (ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c)) := by
  let C := ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c)
  have hm := leaf_measurable H (correction_continuous H h.regular)
    (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)
  rw [mixedLp,timeLp,if_pos hm]
  refine le_trans (eLpNorm_mono_enorm_ae ?_) ((Time.time_const (3*C)).trans_le
    (by unfold C; exact le_of_eq (by ring)))
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  rw [enorm_eq_self,enorm_eq_self]
  have hl := H.low.connection w
  unfold Low.connectionSize at hl
  have hg : leafLp F g w s 4 (symbolLength g) ≤ 1 :=
    le_add_self.trans ((le_iSup₂_of_le s hs le_rfl).trans
      ((le_add_self.trans hl).trans (ENNReal.ofReal_le_one.mpr (by linarith))))
  have hc : Continuous (F.pullScalar w (symbolLength g) s) :=
    (Bulk.symbols_continuous H).comp (F.chart w hs).1.continuous
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4 hc.aestronglyMeasurable ?_)
    (mul_le_of_le_one_right zero_le hg)
  refine .of_forall fun y => ?_
  rw [Phase.pullScalar,correction,enorm_mul,enorm_norm,mul_comm]
  exact mul_le_mul_left (Bulk.vector_bound H h (F.mem w ⟨hs,trivial⟩)) _

end Mixed
end Curvature.Initial.ForcedStrip.VectorTrace
