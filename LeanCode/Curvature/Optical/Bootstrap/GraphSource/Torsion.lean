import Curvature.Optical.Bootstrap.GraphSource.Four
import Curvature.Optical.Hodge.Codazzi
import Curvature.Optical.Massive.Correction.Increment.Trace

/-!
# The torsion source on a closed face

For `st:fd113-1:graph-source`, subtract the signed beta row on
the cut from the weighted Codazzi contraction. Both identities
are already available at the time caps. The lapse derivative
combines with kappa to give the incoming one-form.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (first second)
open Tensor (oneFormEquiv)

local notation "D" => Planar.strip s

def quadratic (i : Fin 2) (z : PlaneEvent) :=
  ∑ j, (second A.setting A.setting.χ j j z * first A.setting A.setting.kappaBar i z -
    second A.setting A.setting.χ i j z * first A.setting A.setting.kappaBar j z)

theorem torsion {z : PlaneEvent} (hz : z ∈ D) (i : Fin 2) :
    first A.setting A.setting.torsionQ i z =
      A.setting.n z * (-first A.setting A.setting.β i z + quadratic A i z) := by
  let e := A.setting.e z.1 z.2
  have he := A.setting.ortho hz
  have hβ := (CutTrace.rows A.setting).beta z.1 hz.1 z.2 i
  have hc : A.setting.curlTrace A.setting.χ hz e (e i) =
      CutTrace.divergence A.setting A.setting.χ hz.1 i z.2 -
        CutTrace.dTrace A.setting A.setting.χ hz.1 i z.2 := by
    rw [Hodge.Geometry.curlTrace,Finset.sum_sub_distrib]
    rfl
  change oneFormEquiv X (A.setting.torsionQ z) (e i) = _
  rw [← A.setting.codazzi_all hz he,A.setting.curl_K hz he,hc,A.setting.dot_eq hz he,
    Hodge.Geometry.τ,A.setting.tr_eq hz he,hβ]
  congr 1
  simp only [quadratic,CutTrace.trace,CutTrace.dot,second,first,Hodge.Geometry.kappaBar,
    Pi.sub_apply,map_sub,LinearMap.sub_apply,Fin.sum_univ_two,e]
  ring

open Massive.Correction.Increment (Bound)
open Massive.FaceTraces.Inputs (fourCost)

theorem quadratic_bound (t : Time s) (i : Fin 2) :
    Bound 2 (fun x => quadratic A i (t,x)) (4 * (fourCost (massiveCost K₀) * η)^2) := by
  obtain ⟨hχ,_,hk⟩ := Massive.Correction.Increment.traces A.massive A.small C t
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have he (j) := ((hχ j j).mul (r := 2) (hk i)).add ((hχ i j).mul (r := 2) (hk j)).neg
    (by norm_num)
  simp only [quadratic,sub_eq_add_neg]
  refine (Bound.sum he (by norm_num)).mono ?_
  exact le_of_eq (by ring)

end Curvature.Optical.Bootstrap.GraphSource
