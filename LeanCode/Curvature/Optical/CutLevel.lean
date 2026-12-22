import Curvature.Optical.CutLevel.Lift
import Curvature.Optical.ClosedData.Intrinsic

/-!
# Tangent identifications on the open and closed optical cuts

The lifts below complete `st:ff098-1:level`. Their values in the
ambient tangent spaces are the geometric inclusions. Thus the range
and the orthogonal complement statements in `CutLevel.Lift` apply
directly to the screens and the null generators in the optical data.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (t : I) {v : ℝ} (q : (f.cutLevel t).level v)

def cutLift : (f.cutLevel t).Lift q (f.screen.fibre (t,q.val)) := by
  letI := tangent_finite A (t,q.val)
  let C := f.cutLevel t
  let j := mfderiv S A (fun x => (t,x)) q.val
  have hp : (t,q.val) ∈ O := q.property.1
  refine CutLevel.Lift.ofMap (f.screen.validAt hp)
    ((tangent_finrank (I := A) (t,q.val)).trans f.dimension_four)
    (j.toLinearMap.comp (C.inclusion q).toLinearMap) ?_ ?_
  · intro w
    rw [f.screen_iff hp,Phase.clock_derivative]
    have h := (C.tangent_iff q _).mp ⟨w,rfl⟩
    have he := mfderiv_comp_apply q.val
      ((f.smooth.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
      ((leaf_smooth t q.val).mdifferentiableAt (by simp)) (C.inclusion q w)
    refine ⟨?_,he.symm.trans h⟩
    change (mfderiv S A (fun x => (t,x)) q.val (C.inclusion q w) : ℝ × E).1 = 0
    rw [leaf_deriv]
  · intro u w
    change a.metric (t,q.val) (j (C.inclusion q u)) (j (C.inclusion q w)) = _
    unfold j
    rw [leaf_deriv,leaf_deriv,a.metric_apply]
    simp only [mul_zero,zero_add]
    rfl

theorem cutLift_apply (w : (f.cutLevel t).tangent q) :
    ((f.cutLift t q).e w).val = (0,(f.cutLevel t).inclusion q w) :=
  leaf_deriv t q.val _

end Negative

namespace ClosedData

variable {a c t v : ℝ} (d : ClosedData a c E M) (ht : t ∈ Icc a c)
    (q : (d.cutLevel ht).level v) {χ : OpenPartialHomeomorph M E}

theorem cut_mem : (t,q.val) ∈ d.domain := ⟨mem ht,q.property.1⟩

def cutLift : (d.cutLevel ht).Lift q (d.screen (t,q.val) (d.cut_mem ht q)) := by
  letI := tangent_finite S q.val
  let C := d.cutLevel ht
  let j := (LinearMap.inr ℝ ℝ (TangentSpace S q.val)).comp (C.inclusion q).toLinearMap
  have hp := d.cut_mem ht q
  refine CutLevel.Lift.ofMap (d.screen_valid hp) ?_ j ?_ ?_
  · rw [finrank_prod,finrank_self,tangent_finrank (I := S),C.dimension]
  · intro w
    exact (d.screen_iff hp _).mpr ⟨rfl,(C.tangent_iff q _).mp ⟨w,rfl⟩⟩
  · intro u w
    change d.flat (t,q.val) hp (0,C.inclusion q u) (0,C.inclusion q w) = _
    rw [d.flat_apply]
    simp only [mul_zero,zero_add]
    rfl

theorem cutLift_apply (w : (d.cutLevel ht).tangent q) :
    ((d.cutLift ht q).e w).val = (0,(d.cutLevel ht).inclusion q w) := rfl

/-- The same inclusion in the spatial chart used to compute cap jets. -/
def cutLiftIn (hχ : χ ∈ maximalAtlas S ∞ M) (hx : q.val ∈ χ.source) :
    (d.cutLevel ht).Lift q (d.screenIn hχ (d.cut_mem ht q) hx) := by
  let C := d.cutLevel ht
  let j := (LinearMap.inr ℝ ℝ E).comp
    ((differential hχ hx).toLinearEquiv.toLinearMap.comp (C.inclusion q).toLinearMap)
  have hp := d.cut_mem ht q
  refine CutLevel.Lift.ofMap (d.screenIn_valid hχ hp hx) d.interior.dimension_four j ?_ ?_
  · intro w
    have hw := ((d.cutLift ht q).e w).property
    rw [Screen.mem,d.cutLift_apply] at hw
    rw [Screen.mem]
    change d.metricIn χ (coords χ (t,q.val)) (d.TIn χ (coords χ (t,q.val))) (j w) = 0 ∧
      d.metricIn χ (coords χ (t,q.val)) (0,d.VIn χ (coords χ (t,q.val))) (j w) = 0
    refine ⟨?_,?_⟩
    · rw [d.TIn_pair hx hp.1,show (j w).1 = 0 from rfl,mul_zero]
    · have h : d.flat _ hp (d.V (t,q.val)) (0,C.inclusion q w) = 0 := hw.2
      rw [d.flat_coordinates hχ hp hx] at h
      rw [d.VIn_eq hχ hp hx]
      exact h
  · intro u w
    have he := (d.cutLift ht q).metric u w
    rw [Screen.gamma_apply,d.cutLift_apply,d.cutLift_apply] at he
    exact (d.flat_coordinates hχ hp hx (0,C.inclusion q u) (0,C.inclusion q w)).symm.trans he

theorem cutLiftIn_apply (hχ : χ ∈ maximalAtlas S ∞ M) (hx : q.val ∈ χ.source)
    (w : (d.cutLevel ht).tangent q) :
    ((d.cutLiftIn ht q hχ hx).e w).val = (0,differential hχ hx ((d.cutLevel ht).inclusion q w)) := rfl

end ClosedData
end Curvature.Optical
