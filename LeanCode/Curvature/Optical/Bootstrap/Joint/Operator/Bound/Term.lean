import Curvature.Optical.Bootstrap.Joint.Operator.Bound.Input
import Curvature.Optical.Bootstrap.Joint.Path.Output
import Curvature.Optical.Bootstrap.Joint.Coefficients

/-!
# One linear term in the integrated system

In `st:fd112-2:mass`, the absolute primitive estimate handles
every L² input. Invoke the Fourier estimate only on inputs with
finite mixed sum. Both estimates use the same coefficient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Response

open Sharp (Cutoff slab primitive)
open Sharp.Euclidean (M)
open Resolvent (Slab mixed)
open Integrated (term coeffCost)
open Planar.Euclidean (Output)

variable {s b m : ℝ} {C : Cutoff} {V W E : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : System s →L[ℝ] Slab s W} {v : PlaneEvent → V}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

private theorem slab_bound {f : PlaneEvent → E} {k : ℝ≥0∞}
    (hs : s ≤ 1) (hf : Output s f)
    (hk : (⨆ t ∈ Icc 0 s, eLpNorm (fun x => primitive s f (t,x)) 2 volume) ≤ k) :
    eLpNorm (primitive s f) 2 (slab s) ≤ k := by
  refine ((output_path' hf).norm_le hs).trans (iSup_le fun t => ?_)
  exact (iSup₂_le_iff.mp hk) t.val t.property

theorem single (D : V →L[ℝ] W →L[ℝ] E) (hs : s ∈ Ioc 0 1)
    (hv : ContDiffOn ℝ ∞ v (Planar.strip s)) (hm : M s v ≤ ENNReal.ofReal m)
    (hp : InputBounds C P b) :
    Response C s (fun y => term D v (P y)) (ENNReal.ofReal (termCost D b) * ENNReal.ofReal m) := by
  have ha : AEStronglyMeasurable v (slab s) := by
    rw [Sharp.slab_closed]
    exact hv.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have he (y) := Integrated.coefficient C D hs.1 ha
    (hm.trans_lt ENNReal.ofReal_lt_top) (Lp.memLp (P y))
  refine ⟨fun y => (he y).2.1,fun y => Integrated.measurable D ha (Lp.memLp (P y)).1,
    term_add D v P,term_smul D v P,fun y => ?_,fun y hy => ?_⟩
  · refine (slab_bound hs.2 (he y).2.1 (he y).2.2.1).trans
      (term_bound D ?_ ((Coefficients.ray_le_M _ _).trans hm) (hp.norm y))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hfin := (hp.fourier y).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy)
  exact ((he y).2.2.2 hfin).trans (term_bound D
    (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (le_max_right _ _))) hm (hp.fourier y))

end Curvature.Optical.Bootstrap.Joint.Response
