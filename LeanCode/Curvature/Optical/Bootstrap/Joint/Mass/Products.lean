import Curvature.Optical.Bootstrap.Resolvent.Comparison.Words
import Curvature.Optical.Bootstrap.WeakRay.Geometry.Lists
import Curvature.Optical.Bootstrap.Integrated.Primitive

/-!
# Constant maps for the mass row

For `st:fd112-2:mass` pair the whole derivative of a one-form
with the outgoing shear. Its direction is the first slot. Read
only the first component of a scalar pair when multiplying by
the expansion. The five remaining inputs are quadratic products.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Mass

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Heat (Profiles)
open Integrated (term)
open Resolvent (gradientWords)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "One" => ListSpace 1
local notation "Two" => ListSpace 2

def pairGrad : Two →L[ℝ] Gradient 2 One →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _)
    (gradientWords 1).toContinuousLinearEquiv.toContinuousLinearMap

def pairRho : ℝ →L[ℝ] X →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj 0)

def scale : ℝ →L[ℝ] Two →L[ℝ] Two := ContinuousLinearMap.lsmul ℝ ℝ

theorem pairRho_apply (t : ℝ) (u : X) : pairRho t u = t * u 0 := rfl

theorem scale_apply (t : ℝ) (u : Two) : scale t u = t • u := rfl

theorem inner_one (u v : One) : ⟪u,v⟫_ℝ = ∑ i : Fin 2, u ![i] * v ![i] := by
  rw [Sharp.Euclidean.dot]
  let e : Fin 2 ≃ Sharp.Frame.Word 1 :=
    ⟨fun i => ![i],fun w => w 0,fun _ => rfl,fun _ => by funext i; fin_cases i; rfl⟩
  exact (e.sum_comp (fun i => u i * v i)).symm

theorem inner_two (u v : Two) :
    ⟪u,v⟫_ℝ = ∑ i : Fin 2, ∑ j : Fin 2, u ![i,j] * v ![i,j] := by
  rw [real_inner_comm,Massive.inner_two ℝ]
  simp

theorem pairGrad_apply (u : Two) (v : Gradient 2 One) :
    pairGrad u v = ∑ i : Fin 2, ∑ j : Fin 2, u ![i,j] * v i ![j] := by
  change ⟪u,gradientWords 1 v⟫_ℝ = _
  rw [inner_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (u ![i,j] * ·) (Resolvent.gradientWords_apply v i ![j])

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

def zetaDiff := -A.setting.list A.setting.kappaBar - A.setting.list A.setting.zeta

def dnZeta := WeakRay.dnTensor A (A.setting.list A.setting.zeta)

def zetaSquare := term (WeakRay.tensor 1) (A.setting.list A.setting.zeta)
  (A.setting.list A.setting.zeta)

def tauBarH := term scale A.tauBar (A.setting.list A.H)

def hatPair := term (innerSL ℝ) (A.setting.list A.H) (A.setting.list A.HBar)

def quadratic :=
  let k := A.setting.list A.setting.kappa
  let ζ := A.setting.list A.setting.zeta
  (2:ℝ) • term (innerSL ℝ) k k + (4:ℝ) • term (innerSL ℝ) k ζ -
    (2:ℝ) • term (innerSL ℝ) (k + ζ) (A.setting.list A.v)

end Curvature.Optical.Bootstrap.Joint.Mass
