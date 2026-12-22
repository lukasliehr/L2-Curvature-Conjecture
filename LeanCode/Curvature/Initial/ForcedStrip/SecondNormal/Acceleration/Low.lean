import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration.Pointwise
import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration.Gradient

/-!
# Acceleration norms and the first variation without derivatives

Lemma 49.26 (`st:initial-angular:Z-bounds`), part 1. Use the identity
δα = ∇_N W + Θ W for these norms. The order-one-half estimate for
the normal derivative gives the mixed fourth norm on the leaves.
The estimates here retain their numerical coefficients for the
differentiated products.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Low (vectorSize)
open Norms (timeMeasure timeSup leafLp stripSup stripLp mixedLp mixedComponents magnitude)
open FirstNormal.Bulk (Estimate p_continuous W_continuous theta_continuous p_four theta_four dp_two)
open FirstNormal (alpha_le)
open LapseMultipliers (size_continuous tangent_continuous normal_continuous)
open SecondLapse.Factors (vector_four)
open Forcing (MixedEstimate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁)
local notation "α" => F.alpha g w
local notation "β" => F.δα w g d 1
local notation "θ" => F.thetaArray g w
local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "C" => ENNReal.ofReal C₁
local notation "D" => (C * ENNReal.ofReal ε)
local notation "L" => ENNReal.ofReal CL

include H

theorem alpha_continuous (w : Sphere) :
    ContinuousOn (vectorSize g (F.alpha g w)) (F.S w) :=
  size_continuous H ((H.inverse.joint_alpha H.ambient).restrict w).smooth.continuousOn

theorem delta_continuous (d : Direction w) :
    ContinuousOn (vectorSize g (F.δα w g d 1)) (F.S w) :=
  size_continuous H (regular_alpha H d 1).smooth.continuousOn

include hsmall

theorem alpha_sup_four (w : Sphere) :
    timeSup (fun s => leafLp F g w s 4 (vectorSize g (F.alpha g w))) ≤ 2 * Z := by
  refine iSup₂_le fun s hs => ?_
  have h₀ : leafLp F g w s 4 (vectorSize g (F.dP g w (F.a g w))) ≤ Z :=
    (le_iSup₂_of_le s hs le_rfl).trans (SecondLapse.Factors.p_four H w)
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2)
    (g := F.pullScalar w (vectorSize g (F.dP g w (F.a g w))) s) (.of_forall fun y => ?_) _) ?_
  · have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
    rw [Phase.pullScalar,Phase.pullScalar,Real.norm_of_nonneg
      (show 0 ≤ vectorSize g (F.alpha g w) _ from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ vectorSize g (F.dP g w (F.a g w)) _ from Real.sqrt_nonneg _)]
    exact alpha_le H hx (Volume.half H w hsmall _ hx)
  · rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right h₀ _

theorem base_two (w : Sphere) :
    Estimate F g w 2 (vectorSize g (F.alpha g w)) (2 * (29 * Z)) := by
  have hh := (Forcing.First.p_two H hsmall w).scale 2
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨alpha_continuous H w,hh.compare (fun _ _ => Real.sqrt_nonneg _)
    (fun x hx => alpha_le H hx (Volume.half H w hsmall x hx))⟩

theorem base_four (w : Sphere) :
    Estimate F g w 4 (vectorSize g (F.alpha g w)) (2 * (8 * Z)) := by
  have hh := (p_four H hsmall w).scale 2
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨alpha_continuous H w,hh.compare (fun _ _ => Real.sqrt_nonneg _)
    (fun x hx => alpha_le H hx (Volume.half H w hsmall x hx))⟩

theorem base_mixed (w : Sphere) :
    MixedEstimate F g w 4 (vectorSize g (F.alpha g w)) (2 * Z * 2) :=
  MixedEstimate.of_leaf H (alpha_continuous H w) (alpha_sup_four H hsmall w)

theorem base_derivative (w : Sphere) :
    Estimate F g w 2 (F.vectorPLength g w (F.alpha g w)) (2 * (2 * (29*Z) + 4*(8*Z)^2)) := by
  have hh := (((dp_two H hsmall w).scale 2).add
    ((p_four H hsmall w).sq.scale 4) (by norm_num)).scale 2
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨tangent_continuous H ((H.inverse.joint_alpha H.ambient).restrict w),
    hh.compare (fun _ _ => Real.sqrt_nonneg _) (fun x hx => alpha_point H hx (Volume.half H w hsmall x hx))⟩

omit hsmall in
theorem velocity_strip {p : ℝ≥0∞} {A : ℝ≥0∞} (d : Direction w)
    (hb : stripLp F g w p (F.vectorDLength g w (F.W w g d)) ≤ A) :
    Estimate F g w p (vectorSize g (F.vectorN g w (F.W w g d))) A := by
  refine ⟨normal_continuous H (H.inverse.regular_W H.ambient d),le_trans (eLpNorm_mono_ae ?_) hb⟩
  filter_upwards [ae_restrict_mem (μ := Continuity.dV g) (Volume.closed w F).measurableSet]
    with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ vectorSize g (F.vectorN g w (F.W w g d)) x from
      Real.sqrt_nonneg _),Real.norm_of_nonneg (show 0 ≤ F.vectorDLength g w (F.W w g d) x from
      Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (show 0 ≤ F.vectorDLength g w (F.W w g d) x from Real.sqrt_nonneg _)
  rw [LapseMultipliers.derivative_sq H hx]
  exact le_add_of_nonneg_left (sq_nonneg _)

include hfirst

theorem variation_two : Estimate F g w 2 (vectorSize g β) (D + 8*Z*C) := by
  have hθ : Estimate F g w 2 (magnitude g θ) (8*Z) := by
    refine ⟨theta_continuous H w,?_⟩
    simpa using FirstNormal.bulk_of_uniform H hsmall (by decide : 0 < (2:ℕ))
      (theta_continuous H w) (A := Z) (fun s hs => by
        simpa using (show leafLp F g w s 2 (magnitude g θ) ≤ Z from
          (le_iSup₂_of_le s hs le_rfl).trans (SecondLapse.Factors.theta_two H w)))
  have hh := (velocity_strip H d hfirst.derivative_two).add
    (hθ.right (W_continuous H d)) (by norm_num)
  exact ⟨delta_continuous H d,(hh.compare (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx => delta_le H d hx)).trans (add_le_add_right (mul_le_mul_right hfirst.normal _) _)⟩

theorem variation_four : Estimate F g w 4 (vectorSize g β) (D + 8*Z*C) := by
  have hh := (velocity_strip H d hfirst.derivative_four).add
    ((theta_four H hsmall w).right (W_continuous H d)) (by norm_num)
  exact ⟨delta_continuous H d,(hh.compare (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx => delta_le H d hx)).trans (add_le_add_right (mul_le_mul_right hfirst.normal _) _)⟩

omit hsmall in
theorem variation_mixed : MixedEstimate F g w 4 (vectorSize g β) (L * D + Z * 2 * C) := by
  have hr := Forcing.regular_U H d
  have hc := size_continuous H hr.smooth.continuousOn
  have hm : AEMeasurable (fun s => Norms.componentsH F w s (1/2) (Phase.coordinate U))
      timeMeasure :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      Measurable.scalar_ae (VectorTrace.regular_component hr i) _
  have hu : MixedEstimate F g w 4 (vectorSize g U) (L * D) :=
    ⟨hc,(Norms.time_le 2 L (MixedEstimate.measurable H hc 4) hm
      (fun _ hs => vector_four H hr hs)).trans (mul_le_mul_right hfirst.normal_half _)⟩
  have ht := MixedEstimate.of_leaf H (theta_continuous H w) (SecondLapse.Factors.theta_four H w)
  refine (hu.add H (ht.right_bound H (W_continuous H d) hfirst.normal)
    (by norm_num)).mono H (delta_continuous H d) ?_
  intro x hx
  rw [abs_of_nonneg (show 0 ≤ vectorSize g β x from Real.sqrt_nonneg _)]
  exact delta_le H d hx

end Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
