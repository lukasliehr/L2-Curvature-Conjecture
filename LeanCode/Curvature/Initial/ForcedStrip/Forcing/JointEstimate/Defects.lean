import Curvature.Initial.ForcedStrip.Forcing.Joint
import Curvature.Initial.ForcedStrip.Forcing.First
import Curvature.Initial.ForcedStrip.VectorTrace.Time.Trace

/-!
# Compactly supported differentiated constraints

Lemma 49.16 (`st:initial-angular:r-forcing`). Both covariant
momentum and scalar derivative terms vanish outside the same
compact set in (S1). Bound their length first and then take
the geometric strip norm using its volume density.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate

def defects (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  2 * Annulus.covJ g k x (F.N g w x) (F.W w g d x) +
    fderiv ℝ (Annulus.E g k) x (F.W w g d x)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

private theorem two_form {G : RicciCoordinates.Mat 3} (hp : G.PosDef)
    (T : Chart.Form Ambient) (u v : Ambient) :
    |T u v| ≤ Continuity.norm₂ G (fun y z => T y z) * length G u * length G v := by
  have he : (∑ i, T.flip v (frame G i) ^ 2) ≤
      (Continuity.norm₂ G (fun y z => T y z) * length G v)^2 := by
    rw [mul_pow,Continuity.norm₂,Real.sq_sqrt (by positivity),Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := pow_le_pow_left₀ (abs_nonneg _) (linear_le hp (T (frame G i)) v) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at hi
    exact hi
  exact (linear_le hp (T.flip v) u).trans ((mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),he⟩)
    (Real.sqrt_nonneg _)).trans_eq (mul_right_comm _ _ _))

theorem covJ_le (g k : Field) (x u v : Ambient) (hp : (g x).PosDef) :
    |Annulus.covJ g k x u v| ≤ Annulus.covJLength g k x * length (g x) u * length (g x) v := by
  let T : Chart.Form Ambient := (form 1).comp (fderiv ℝ (Annulus.J g k) x) -
    (ContinuousLinearMap.compL ℝ Ambient Ambient ℝ (form 1 (Annulus.J g k x))).comp
      (Chart.christoffel (field g) x)
  have he (y z : Ambient) : T y z = Annulus.covJ g k x y z := by
    simp [T,Annulus.covJ,Parabolic.Graph.form_one]
  simpa only [he,Annulus.covJLength] using two_form hp T u v

theorem defects_zero {U : Set Ambient}
    (hu : tsupport (Annulus.E g k) ∪ tsupport (Annulus.J g k) ⊆ U)
    (hx : x ∉ U) : defects F g k w d x = 0 := by
  have he : x ∉ tsupport (Annulus.E g k) := fun h => hx (hu (Or.inl h))
  have hj : x ∉ tsupport (Annulus.J g k) := fun h => hx (hu (Or.inr h))
  simp [defects,Annulus.covJ,fderiv_of_notMem_tsupport ℝ he,
    fderiv_of_notMem_tsupport ℝ hj,image_eq_zero_of_notMem_tsupport hj]

include H

theorem defects_pointwise (hx : x ∈ S) :
    ‖defects F g k w d x‖ₑ ≤ 3 * A * M := by
  have hd := H.ambient.defects
  unfold geometricC1 at hd
  have he : ENNReal.ofReal (Annulus.dELength g k x) ≤ A :=
    (le_iSup (fun y => ENNReal.ofReal (Annulus.dELength g k y)) x).trans
      (le_add_self.trans (le_self_add.trans (le_self_add.trans hd)))
  have hj : ENNReal.ofReal (Annulus.covJLength g k x) ≤ A :=
    (le_iSup (fun y => ENNReal.ofReal (Annulus.covJLength g k y)) x).trans
      (le_add_self.trans hd)
  have hu := H.ambient.data.positive x
  have hh := covJ_le g k x (N x) (W x) hu
  rw [normal_length H hx,mul_one] at hh
  have hv : ENNReal.ofReal (length (g x) (W x)) ≤ M := by
    rw [← Real.norm_of_nonneg (show 0 ≤ length (g x) (W x) from Real.sqrt_nonneg _),ofReal_norm]
    exact le_iSup₂_of_le x hx le_rfl
  have ha := ENNReal.ofReal_le_ofReal hh
  have hb := ENNReal.ofReal_le_ofReal (linear_le hu (fderiv ℝ (Annulus.E g k) x) (W x))
  rw [ENNReal.ofReal_mul (show 0 ≤ Annulus.covJLength g k x from Real.sqrt_nonneg _)] at ha
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hb
  rw [defects]
  refine (enorm_add_le ..).trans ?_
  rw [enorm_mul,← ofReal_norm (2:ℝ),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,← ofReal_norm,Real.norm_eq_abs,← ofReal_norm,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_right (ha.trans (mul_le_mul' hj hv)) 2)
    (hb.trans (mul_le_mul' he hv))).trans_eq (by ring)

theorem defects_two : Estimate F g w 2 (defects F g k w d) (24 * C * A * M) := by
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  refine ⟨(continuousOn_const.mul (Joint.continuous_momentum H hw)).add
    (Joint.continuous_energy H hw),?_⟩
  obtain ⟨U,hU,_,hs,hu⟩ := H.ambient.compact
  let f := U.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hU.measurableSet
  have hb : stripLp F g w 2 f ≤ 8 * C := by
    refine (VectorTrace.Time.measure_le H w (by norm_num : (1:ℝ≥0∞) ≤ 2) f).trans
      (mul_le_mul_right ?_ _)
    rw [show f = _ from rfl,eLpNorm_indicator_const hU.measurableSet (by norm_num)
      (by norm_num),enorm_one,one_mul,ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_le_rpow hs (by norm_num)).trans
      ((ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr H.ambient.constant)
        (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (ENNReal.rpow_one _))
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := 3 * A * M) 2
    hf.aestronglyMeasurable ?_) ((mul_le_mul_right hb _).trans_eq (by ring))
  filter_upwards [ae_restrict_mem (μ := dV g) (Volume.closed w F).measurableSet] with x hx
  by_cases hxU : x ∈ U
  · rw [show f x = 1 from indicator_of_mem hxU _,enorm_one,mul_one]
    exact defects_pointwise H d hx
  rw [defects_zero d hu hxU,enorm_zero]
  exact zero_le

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
