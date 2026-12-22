import Curvature.Optical.Bootstrap.GraphSource.Equation
import Curvature.Optical.Bootstrap.GraphSource.Transport

/-!
# Incoming curvature in the first block

Lemma `st:fd113-1:graph-source`. Differentiate the incoming components
in the parallel frame before testing. The same remainder and datum
apply in the open interval and at the two one-sided time caps.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Sobolev.VectorDistribution (L1Loc)
open Heat (Profiles)
open Heat.Parameter (Time)
open SectionCurl.Commutator (D T D_smooth)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

theorem transport_deriv (ht : t ∈ Ioo 0 s) (x : X) (i : Fin 2) :
    HasDerivAt (fun r => CutTrace.betaBar A.setting i (r,x)) (transportEntry A i (t,x)) t :=
  (betaBar_deriv A ht x i).congr_deriv (bianchi_entry A (z := (t,x)) ht i)

theorem interior : Interior A := by
  intro t ht x
  have hd (i : Fin 2) : HasDerivAt (fun r => slot i (CutTrace.betaBar A.setting i (r,x)))
      (slot i (transportEntry A i (t,x))) t :=
    (slot i).hasFDerivAt.comp_hasDerivAt t (transport_deriv A ht x i)
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).congr_deriv ?_
  rw [Fin.sum_univ_two]
  apply Massive.W₁_ext <;> simp [rate,slot,insert]

theorem equation (t : Time s) (x : X) :
    HasDerivWithinAt (fun r => incoming A (r,x))
      (block₁.expr (A.family.slice t).toPlane (fun y => datum A (t,y)) x + error A (t,x))
      (Icc 0 s) t :=
  classical A (interior A) t x

theorem weak_equation (t : Time s) :
    L1Loc.injection (localField (D_smooth («J» := Time.Domain.closedInterval A.duration)
      T (incoming_smooth A)) t) =
      block₁.weakExpr (A.family.slice t).toPlane (localField (datum_smooth A) t) +
      L1Loc.injection (localField (error_smooth A) t) :=
  distribution A (interior A) t

end Curvature.Optical.Bootstrap.GraphSource
