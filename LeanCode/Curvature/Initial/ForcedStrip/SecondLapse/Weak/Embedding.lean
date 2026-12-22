import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Basic

/-!
# Scalar inclusion from four thirds into order minus one half

For `st:initial-angular:second-A`, the negative embedding in (P3)(i)
uses the actual area norm and the horizontal pullback. Apply it on
the open interval of times where the scalar extends locally. At
spatial exponent two use the density comparison and order lowering.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate scalar_measurable mixed_combine)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Half
open LapseMultipliers (scalar scalar_length)
open Forcing (scalar_components time_ae_le finite_time_ae)
open Forcing.MixedEstimate (interior_smooth interior_ae)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {p A B : ℝ≥0∞} {u v : Ambient → ℝ}

theorem of_zero (hu : ContinuousOn u (F.S w)) (h : mixedH F w 2 0 u ≤ A) : Half F w u A := by
  refine ⟨hu,le_trans ?_ h⟩
  have hm := scalar_measurable hu
  rw [mixedH,mixedH,timeLp,timeLp,if_pos (hm _),if_pos (hm _)]
  refine eLpNorm_mono_enorm fun s => ?_
  rw [enorm_eq_self,enorm_eq_self]
  exact Norms.lower_le (by norm_num) _

include H

theorem leaf_four_thirds {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2)
    (hu : ContDiffOn ℝ ∞ u (F.inside w)) (hf : leafLp F g w s (4/3) u < ⊤) :
    leafH F w s (-1/2) u ≤ ENNReal.ofReal CL * leafLp F g w s (4/3) u := by
  have hz := interior_smooth hs hu
  have he := (H.calculus.leaf.norms.smooth F g w s (Ioo_subset_Icc_self hs) τ.scalar hz).negative_half hz
  have hm : Norms.magnitude g (scalar ∘ u) = fun x => |u x| :=
    funext fun _ => scalar_length _ _
  have ha : leafLp F g w s (4/3) (fun x => |u x|) = leafLp F g w s (4/3) u :=
    eLpNorm_norm (F.pullScalar w u s)
  rw [Leaf.hRow_ofReal,scalar_components,Leaf.lpRow_ofReal,hm,ha] at he
  exact he hf

theorem of_four_thirds_interior (hu : MixedEstimate F g w (4/3) u A)
    (hs : ContDiffOn ℝ ∞ u (F.inside w)) : Half F w u (ENNReal.ofReal CL * A) := by
  refine ⟨hu.continuous,?_⟩
  by_cases ht : A = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  have hf := hu.bound.trans_lt (lt_top_iff_ne_top.mpr ht)
  refine (time_ae_le (scalar_measurable hu.continuous _) hf ?_).trans
    (mul_le_mul_right hu.bound _)
  filter_upwards [interior_ae,finite_time_ae hf] with s hst hft
  exact leaf_four_thirds H hst hs hft

theorem of_four_thirds (hu : MixedEstimate F g w (4/3) u A)
    (hs : ContDiffOn ℝ ∞ u (F.S w)) : Half F w u (ENNReal.ofReal CL * A) :=
  of_four_thirds_interior H hu (hs.mono fun _ hx => hx.1)

theorem of_strip (hsmall : CL*ε ≤ 1/2) (hu : Estimate F g w 2 u A) :
    Half F w u (4*A) := of_zero hu.continuous (Forcing.First.mixed_zero H hsmall hu)

theorem of_two (hsmall : CL*ε ≤ 1/2) (hu : MixedEstimate F g w 2 u A) :
    Half F w u (2*A) := by
  have hc : Norms.factor CL ε ≤ 2 := by
    have hg := LapseMultipliers.vector_cost H hsmall
    have he : Norms.cost 1 0 = 6 := by
      norm_num [Norms.cost,Norms.count,Fintype.card_congr LapseMultipliers.vectorIndex]
    rw [Norms.upperCost,he,ENNReal.ofReal_ofNat] at hg
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (6:ℝ≥0∞) ≠ 0) (by norm_num)).mp
      (hg.trans_eq (by norm_num))
  refine of_zero hu.continuous (le_trans (Norms.time_le 2 (Norms.factor CL ε)
    (scalar_measurable hu.continuous _) (MixedEstimate.measurable H hu.continuous 2) ?_)
    (mul_le_mul' hc hu.bound))
  intro s hs
  exact (Norms.scalar H.ambient hs (H.low.slope_bound w s hs)
    (hu.continuous.comp_continuous (F.chart w hs).1.continuous
      (fun _ => F.mem w ⟨hs,trivial⟩))).1

end Half
end Curvature.Initial.ForcedStrip.SecondLapse
