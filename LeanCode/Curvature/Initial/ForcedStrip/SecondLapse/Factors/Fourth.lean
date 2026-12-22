import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Basic
import Curvature.Initial.ForcedStrip.Forcing.Estimates.Basic
import Curvature.Initial.ForcedStrip.Forcing.Velocity.Basic

/-!
# Uniform and mixed fourth norms at the second lapse variation

Lemma 49.25 (`st:initial-angular:second-A`). Use the area fourth
norm after applying the order-one-half embedding to the horizontal
row. For an essential supremum in time the square of the norm is
a second norm, so the closed-time Fatou bound applies.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse.Factors
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Phase (coordinate)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafH mixedH leafLp mixedLp stripSup stripLp mixedComponents
  multiplier magnitude components componentsH)
open Low (vectorSize)
open Forcing (MixedEstimate scalar_components vector_components)
open LapseMultipliers (scalar scalar_length vector vector_length)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} {s : ℝ} {A : ℝ≥0∞}
    (H : Datum τ CL ε g k F) (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

local notation "b" => F.secondLapse w g d
local notation "r" => F.r w g d
local notation "Z" => F.Z w g d
local notation "D" => (ENNReal.ofReal C₁ * ENNReal.ofReal ε)
local notation "m" => ENNReal.ofReal M
local notation "L" => ENNReal.ofReal CL

private theorem fourth_eq_square (F : Phase) (g : Field) (w : Sphere) (s : ℝ)
    (u : Ambient → ℝ) :
    leafLp F g w s 2 (fun x => ‖u x‖^2) = leafLp F g w s 4 u ^ 2 := by
  simpa only [Real.rpow_two,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
    show (2:ℝ≥0∞)*2 = 4 by norm_num] using!
    eLpNorm_norm_rpow (μ := F.chartArea g w s) (p := 2) (F.pullScalar w u s)
      (by norm_num : (0:ℝ) < 2)

include H

theorem fourth_sup {u : Ambient → ℝ} (hu : ContinuousOn u (F.S w))
    (ht : ∀ᵐ s ∂timeMeasure, leafLp F g w s 4 u ≤ A) :
    timeSup (fun s => leafLp F g w s 4 u) ≤ A := by
  have he : timeSup (fun s => leafLp F g w s 2 (fun x => ‖u x‖^2)) ≤ A^2 := by
    refine FirstNormal.timeSup_le H (f := fun x => ‖u x‖^2) (hu.norm.pow 2) ?_
    filter_upwards [ht] with s hs
    rw [fourth_eq_square]
    exact pow_le_pow_left₀ zero_le hs _
  refine iSup₂_le fun s hs => ?_
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [← fourth_eq_square]
  exact (le_iSup₂_of_le s hs le_rfl).trans he

theorem fourth_of_mixed {u : Ambient → ℝ} (hu : ContinuousOn u (F.S w))
    (ht : mixedLp F g w ⊤ 4 u ≤ A) :
    timeSup (fun s => leafLp F g w s 4 u) ≤ A := by
  refine fourth_sup H hu ?_
  simpa using LapseMultipliers.ae_leaf (n := 4) (by simpa using ht :
    mixedLp F g w ⊤ (↑(4:ℕ)) u ≤ A)

theorem tensor_four {i j : ℕ} (ht : (i,j) ∈ τ.members)
    {T : Ambient → AmbientTensor i j} (hT : Regular (F.S w) T) (hs : s ∈ times 2) :
    leafLp F g w s 4 (magnitude g T) ≤ L * componentsH F w s (1/2) (components T) := by
  by_cases hh : componentsH F w s (1/2) (components T) = ⊤
  · rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  have he := (H.calculus.leaf.norms.smooth F g w s hs ht
    (FirstNormal.Half.smooth_components hT s)).fourth
  rw [Leaf.hRow_ofReal,Leaf.lpRow_ofReal] at he
  exact he (lt_top_iff_ne_top.mpr hh)

theorem scalar_four {u : Ambient → ℝ} (hu : Regular (F.S w) u) (hs : s ∈ times 2) :
    leafLp F g w s 4 u ≤ L * leafH F w s (1/2) u := by
  have he := tensor_four H τ.scalar (T := scalar ∘ u) (hu.post scalar.contDiff) hs
  rw [scalar_components,show magnitude g (scalar ∘ u) = fun x => ‖u x‖ from
    funext fun _ => scalar_length _ _] at he
  exact (eLpNorm_norm (F.pullScalar w u s) (p := 4) (μ := F.chartArea g w s)).symm.le.trans he

theorem vector_four {V : Ambient → Ambient} (hV : Regular (F.S w) V) (hs : s ∈ times 2) :
    leafLp F g w s 4 (vectorSize g V) ≤ L * componentsH F w s (1/2) (coordinate V) := by
  have he := tensor_four H τ.vector (T := vector ∘ V) (hV.post vector.contDiff) hs
  rw [vector_components,show magnitude g (vector ∘ V) = vectorSize g V from
    funext fun x => vector_length (H.ambient.data.positive x) _] at he
  exact he

include hfirst in
theorem r_four : MixedEstimate F g w 4 r (L * D) := by
  have hr := H.inverse.regular_r H.ambient d
  exact ⟨hr.smooth.continuousOn,(Norms.time_le 2 L
    (MixedEstimate.measurable H hr.smooth.continuousOn 4) (Measurable.scalar_ae hr (1/2))
      (fun _ hs => scalar_four H hr hs)).trans (mul_le_mul_right hfirst.r_half _)⟩

include hfirst in
theorem T₁_four :
    timeSup (fun s => leafLp F g w s 4 (magnitude g (F.T₁ w g d))) ≤ L * D := by
  refine iSup₂_le fun s hs => (tensor_four H τ.covariant
    (H.inverse.regular_T₁ H.ambient d) hs).trans ?_
  exact mul_le_mul_right ((le_iSup₂_of_le s hs le_rfl).trans hfirst.trace_theta) _

include hM in
theorem second_four : timeSup (fun s => leafLp F g w s 4 b) ≤ L * m := by
  have hb := H.inverse.regular_secondLapse H.ambient d
  have hh := hM.lapse_half
  rw [mixedH,timeLp,if_pos (Measurable.scalar_ae hb _),eLpNorm_exponent_top] at hh
  refine fourth_sup H hb.smooth.continuousOn ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    enorm_ae_le_eLpNormEssSup (fun s => leafH F w s (1/2) b) timeMeasure] with s hs ht
  rw [enorm_eq_self] at ht
  exact (scalar_four H hb hs).trans (mul_le_mul_right (ht.trans hh) _)

include hM in
theorem Z_normal_four :
    MixedEstimate F g w 4 (vectorSize g (F.vectorN g w Z)) (L * m) := by
  have hz := Forcing.regular_vectorN H (H.inverse.regular_Z H.ambient d)
  have hc := LapseMultipliers.size_continuous H hz.smooth.continuousOn
  have hm : AEMeasurable (fun s => componentsH F w s (1/2)
      (coordinate (F.vectorN g w Z))) timeMeasure :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      Measurable.scalar_ae (VectorTrace.regular_component hz i) _
  exact ⟨hc,(Norms.time_le 2 L (MixedEstimate.measurable H hc 4) hm
    (fun _ hs => vector_four H hz hs)).trans (mul_le_mul_right hM.normal_half _)⟩

end Curvature.Initial.ForcedStrip.SecondLapse.Factors
