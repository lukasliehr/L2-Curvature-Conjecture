import Curvature.Initial.TrialCurvature.Hodge.Slice
import Curvature.Initial.MeasurableScale.Basic

/-!
# Integrated planar Hessian identity

For `st:fd067-2:curvature`, sum the Hodge identities of the two
Hessian columns and integrate in Lebesgue graph time. The resulting
third-derivative size is continuous on the closed strip and lies
in the actual L² space before any absorption argument.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane spatial slope hessian strip)
open Continuity (times box)
open GraphExtension (plus)
open GraphExtension.Decay (Fast)
open Propagation (Controlled Vanishes)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate)
open Planar (D)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f : Label → ℝ} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}


namespace Hodge

variable (h : GraphExtension.Chart g k b c (plus f))
include h

theorem third_mem (i j k : Fin 2) :
    MemLp (fun w => third f w i j k) 2 (volume.restrict (box b)) := by
  obtain ⟨A,hA⟩ := third_control h i j k
  have ht : Planar.Fast GraphTail.tail := by
    refine ⟨(Parabolic.Continuation.Weight.smooth _).continuous,1,zero_le_one,fun y => ?_⟩
    rw [one_mul,abs_of_pos (GraphTail.tail_pos _)]
  have he := ht.mem.comp_snd (volume.restrict (times b))
  rw [← MeasurableScale.box_product] at he
  refine MemLp.of_le_mul (c := A) he
    (hA.cont.aestronglyMeasurable (MeasurableScale.box_measurable b)) ?_
  filter_upwards [ae_restrict_mem (MeasurableScale.box_measurable b)] with w hw
  rw [Real.norm_of_nonneg (GraphTail.tail_pos _).le]
  exact hA.bound w hw

theorem third_cont : ContinuousOn (thirdSize f) (box b) := by
  refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => ?_)
  exact ((third_control h i j k).choose_spec.cont).pow 2

theorem trace_cont : ContinuousOn (laplaceSize f) (box b) := by
  refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ =>
    (continuousOn_finsetSum _ fun j _ => ?_).pow 2)
  exact (third_control h i j j).choose_spec.cont

theorem third_square : Integrable (fun z => thirdSize f z ^ 2) (volume.restrict (box b)) := by
  have he (z) : thirdSize f z ^ 2 = ∑ i, ∑ j, ∑ k, third f z i j k ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp_rw [he]
  refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => ?_)))
  exact (memLp_two_iff_integrable_sq (third_mem h i j k).1).mp (third_mem h i j k)

theorem trace_square : Integrable (fun z => laplaceSize f z ^ 2) (volume.restrict (box b)) := by
  have he (z) : laplaceSize f z ^ 2 = ∑ i, (∑ j, third f z i j j) ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp_rw [he]
  refine integrable_finsetSum _ fun i _ => ?_
  have hm := memLp_finsetSum (f := fun j w => third f w i j j)
    (s := Finset.univ) (fun j _ => third_mem h i j j)
  exact (memLp_two_iff_integrable_sq hm.1).mp hm

omit h in
theorem norm_two {v : Label → ℝ} (hv : ContinuousOn v (box b))
    (hi : Integrable (fun w => v w ^ 2) (volume.restrict (box b))) :
    eLpNorm v 2 (volume.restrict (box b)) =
      ENNReal.ofReal ((∫ w in box b, v w ^ 2) ^ (1/2:ℝ)) := by
  have hm := (memLp_two_iff_integrable_sq
    (hv.aestronglyMeasurable (MeasurableScale.box_measurable b))).mpr hi
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,ENNReal.toReal_ofNat]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,one_div]

end Hodge

theorem hodge (H : NormalizedPrefix C ε g k Q u b) :
    eLpNorm (thirdSize u.solution.f) 2 (volume.restrict (box b)) =
      eLpNorm (laplaceSize u.solution.f) 2 (volume.restrict (box b)) ∧
    eLpNorm (thirdSize u.solution.f) 2 (volume.restrict (box b)) < ⊤ ∧
    ContinuousOn (thirdSize u.solution.f) (box b) := by
  obtain ⟨c,_,_,h,_⟩ := PrefixTilt.extension H
  have ha := Hodge.third_square h
  have hb := Hodge.trace_square h
  have hc := Hodge.third_cont h
  rw [Hodge.norm_two hc ha,Hodge.norm_two (Hodge.trace_cont h) hb]
  refine ⟨?_,ENNReal.ofReal_lt_top,hc⟩
  rw [MeasurableScale.box_product] at ha hb ⊢
  rw [integral_prod _ ha,integral_prod _ hb]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact Hodge.slice_hodge h (H.measures.spatial hs) hs

end Curvature.Initial.TrialCurvature
