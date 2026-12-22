import Curvature.Initial.ForcedStrip.First
import Curvature.Initial.ForcedStrip.Forcing.Weak.Shape

/-!
# Mixed half-order estimates on Cartesian vectors

In Lemma 49.26 (`st:initial-angular:Z-bounds`), fields agree with
their smooth restrictions through both faces. The leaf component
sum is taken before the second norm in time. A finite time bound
supplies finite horizontal rows only almost everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Half

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp regular_prod)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup timeLp timeMeasure
  mixedComponents componentsH components leafH)
open Low (vectorSize)
open Phase (coordinate)
open LapseMultipliers (reciprocal coefficientField)
open FirstNormal.Half (sizeV multV regular_smul measurable_sizeV)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)
    {s : ℝ} {x : Ambient}

/-- A mixed half-order bound on a vector with regular Cartesian coordinates. -/
structure Vec (F : Phase) (w : Sphere) (V : Ambient → Ambient) (a : ℝ≥0∞) : Prop where
  regular : Regular (F.S w) V
  finite : a < ⊤
  bound : mixedComponents F w 2 (1/2) (coordinate V) ≤ a

structure Scalar (F : Phase) (w : Sphere) (f : Ambient → ℝ) (a : ℝ≥0∞) : Prop where
  regular : Regular (F.S w) f
  finite : a < ⊤
  bound : mixedH F w 2 (1/2) f ≤ a

structure Coefficient (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (a : ℝ≥0∞) : Prop where
  regular : Regular (F.S w) V
  finite : a < ⊤
  bound : multV F g w V ≤ a

variable {V Y : Ambient → Ambient} {f : Ambient → ℝ} {a b : ℝ≥0∞}

theorem Vec.enlarge (hV : Vec F w V a) (hb : b < ⊤) (hab : a ≤ b) : Vec F w V b :=
  ⟨hV.regular,hb,hV.bound.trans hab⟩

theorem Vec.congr (hV : Vec F w V a) (hy : Regular (F.S w) Y) (he : EqOn V Y (F.S w)) :
    Vec F w Y a := by
  refine ⟨hy,hV.finite,le_trans ?_ hV.bound⟩
  have h := Norms.time_le 2 1 (measurable_sizeV hy.smooth.continuousOn)
    (measurable_sizeV hV.regular.smooth.continuousOn)
    (fun _ hs => by rw [one_mul,FirstNormal.Half.sizeV_congr hs he])
  rw [one_mul] at h
  exact h

theorem Vec.uniform (hV : Regular (F.S w) V) (ha : a < ⊤)
    (hs : ∀ s ∈ times 2, sizeV F w s V ≤ a) : Vec F w V (a*2) := by
  have hm := measurable_sizeV hV.smooth.continuousOn
  refine ⟨hV,by finiteness,?_⟩
  change timeLp 2 (fun t => sizeV F w t V) ≤ _
  rw [timeLp,if_pos hm]
  refine le_trans (eLpNorm_mono_enorm_ae ?_) (VectorTrace.Time.time_const a).le
  filter_upwards [show ∀ᵐ t ∂timeMeasure, t ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with t ht
  rw [enorm_eq_self,enorm_eq_self]
  exact hs t ht

theorem Vec.add (hV : Vec F w V a) (hY : Vec F w Y b) : Vec F w (V+Y) (a+b) := by
  have h : Regular (F.S w) (V+Y) := (regular_prod hV.regular hY.regular).post
    (contDiff_fst.add contDiff_snd)
  refine ⟨h,ENNReal.add_lt_top.mpr ⟨hV.finite,hY.finite⟩,le_trans ?_
    (add_le_add hV.bound hY.bound)⟩
  simpa only [one_mul,mixedComponents,sizeV] using FirstNormal.Half.time_sum
    (A := 1) (B := 1) (measurable_sizeV h.smooth.continuousOn)
    (measurable_sizeV hV.regular.smooth.continuousOn)
    (measurable_sizeV hY.regular.smooth.continuousOn)
    (.of_forall fun t => by simpa only [one_mul] using FirstNormal.Half.sizeV_add F w t V Y)

theorem Vec.sub (hV : Vec F w V a) (hY : Vec F w Y b) : Vec F w (V-Y) (a+b) := by
  have h : Regular (F.S w) (V-Y) := (regular_prod hV.regular hY.regular).post
    (contDiff_fst.sub contDiff_snd)
  refine ⟨h,ENNReal.add_lt_top.mpr ⟨hV.finite,hY.finite⟩,le_trans ?_
    (add_le_add hV.bound hY.bound)⟩
  simpa only [one_mul,mixedComponents,sizeV] using FirstNormal.Half.time_sum
    (A := 1) (B := 1) (measurable_sizeV h.smooth.continuousOn)
    (measurable_sizeV hV.regular.smooth.continuousOn)
    (measurable_sizeV hY.regular.smooth.continuousOn)
    (.of_forall fun t => by simpa only [one_mul] using FirstNormal.Half.sizeV_sub F w t V Y)

include H

theorem Coefficient.smul (hV : Coefficient F g w V a) (hf : Scalar F w f b) :
    Vec F w (f • V) (ENNReal.ofReal CL * a * b) := by
  have hu := regular_smul hf.regular hV.regular
  have ht := hf.bound.trans_lt hf.finite
  refine ⟨hu,ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV.finite)
    hf.finite,le_trans ?_ (mul_le_mul_right hf.bound _)⟩
  exact Forcing.product_time (measurable_sizeV hu.smooth.continuousOn) hV.finite
    (.of_forall fun _ => hV.bound) ht
    (fun _ hs hc hd => FirstNormal.Half.vector_smul H hs hV.regular hc hf.regular hd)

theorem Coefficient.inner (hV : Coefficient F g w V a) (hY : Vec F w Y b) :
    Scalar F w (fun z => form (g z) (V z) (Y z)) (ENNReal.ofReal CL * a * b) := by
  have hu := (((H.ambient.joint_form F).restrict w).apply hV.regular).apply hY.regular
  have ht := hY.bound.trans_lt hY.finite
  refine ⟨hu,ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV.finite)
    hY.finite,le_trans ?_ (mul_le_mul_right hY.bound _)⟩
  exact Forcing.product_time (Measurable.scalar_ae hu _) hV.finite
    (.of_forall fun _ => hV.bound) ht
    (fun _ hs hc hd => FirstNormal.Half.vector_inner H hs hV.regular hc hY.regular hd)

theorem Vec.smul (hV : Vec F w V a) (hf : Regular (F.S w) f) (hb : b < ⊤)
    (hc : ∀ t ∈ times 2, Leaf.coefficient g F w t (coefficientField f) ≤ b) :
    Vec F w (f • V) (ENNReal.ofReal CL * b * a) := by
  have hu := regular_smul hf hV.regular
  have ht := hV.bound.trans_lt hV.finite
  refine ⟨hu,ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)
    hV.finite,le_trans ?_ (mul_le_mul_right hV.bound _)⟩
  exact Forcing.product_time (measurable_sizeV hu.smooth.continuousOn) hb
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => hc _ hs) ht
    (fun _ hs hf' hv => FirstNormal.Half.scalar_smul H hs hf hf' hV.regular hv)

include hε in
theorem Vec.power (hV : Vec F w V a) {j : ℕ} (hj : j ∈ Icc 1 3) :
    Vec F w (reciprocal F g w j • V) (ENNReal.ofReal (LapseMultipliers.constant CL) * a) := by
  have h := regular_smul (LapseMultipliers.regular H w j) hV.regular
  refine ⟨h,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV.finite,le_trans ?_
    (mul_le_mul_right hV.bound _)⟩
  exact Norms.time_le 2 _ (measurable_sizeV h.smooth.continuousOn)
    (measurable_sizeV hV.regular.smooth.continuousOn) fun _ hs =>
      FirstNormal.Half.power_smul H (First.small H.ambient.constant hε) hs hj hV.regular

end Curvature.Initial.ForcedStrip.SecondNormal.Half
