import Curvature.Graph.Heights.Residual.Basic
import Curvature.Graph.Heights.Residual.Support
import Curvature.Graph.Heights.Extension.Restriction
import Curvature.Graph.Heights.Extension.Source
import Curvature.Graph.Heights.Conjugation.Operator

/-!
# Comparing the two chart equations on the label ball

For Lemma 28.24, the local conjugated operator at zero displacement
agrees with the given global equation on the ball. If the latter
vanishes off the ball, the source extension recovers its entire class.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (Index label working read)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} {D : JacobiData Y} {hd : δ ∈ Ico (-1/2:ℝ) 0}
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    {d : D.Member hg k} {U : Set (Rectangle.Domain (D.core.XSpace δ))}
    {F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ}
    (e : Equation S D hd d U F) {s : ℝ} {u v : D.core.XSpace δ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Equation
open scoped Curvature.Graph.Heights.Conjugation Curvature.Weighted.Elliptic
open Conjugation (Params expression)
open Rectangle (pair)
variable (hc : E.Controlled g Λ)

def allowed (e : Equation S D hd d U F) (P : Ball S i) (hc : E.Controlled g Λ) :=
  Conjugation.domain (E := D.core.XSpace δ) P (P.value D hd d hc) (P.slope D hd d hc) (e.W i)

def localOp (e : Equation S D hd d U F) (P : Ball S i) (hc : E.Controlled g Λ) :=
  Conjugation.operator (E := D.core.XSpace δ) P (P.value D hd d hc) (P.slope D hd d hc) (P.hessian D hd d)
    (e.A i) (e.B i)

def changed (e : Equation S D hd d U F) (P : Ball S i) (hc : E.Controlled g Λ) :=
  residual (E := D.core.XSpace δ) (F := d.atlas.Y δ) (W := Lp ℝ 4 P.μ) F (e.localOp P hc) (P.source D hd d hc)

theorem allowed_open : IsOpen (e.allowed P hc) :=
  Conjugation.domain_open _ _ _ (e.openSet i)

theorem allowed_zero (hu : pair s u ∈ U) : ((s,0),u) ∈ e.allowed P hc := by
  apply Conjugation.base_mem
  intro x
  exact e.permitted i s u hu x (P.inside x.property)

theorem localOp_smooth :
    ContDiffOn ℝ ∞ (e.localOp P hc) (e.allowed P hc) :=
  Conjugation.operator_smooth _ _ _ _ (e.openSet i) (e.leading i) (e.lower i)

theorem localOp_ae {z : Params (D.core.XSpace δ)} (hz : z ∈ e.allowed P hc) :
    ⇑(e.localOp P hc z) =ᵐ[P.μ] fun x =>
      expression P (e.A i) (e.B i) z.1.1 z.1.2 x
        (read S i (rep D hd d z.2) x) (fderiv ℝ (read S i (rep D hd d z.2)) x)
        (inputHessian S D hd d i z.2 x) :=
  Conjugation.operator_ae_of (E := D.core.XSpace δ) P (P.value D hd d hc) (P.slope D hd d hc) (P.hessian D hd d)
    (e.openSet i) (e.leading i) (e.lower i) hz
    (P.value_apply D hd d hc z.2) (P.slope_apply D hd d hc z.2) (P.hessian_ae D hd d z.2)

theorem localOp_zero (hu : pair s u ∈ U) :
    read S i (d.atlas.yRepr δ (F (pair s u))) =ᵐ[P.μ] ⇑(e.localOp P hc ((s,0),u)) := by
  refine ((e.formula i s u hu).filter_mono (ae_mono (Measure.restrict_mono_set _
    P.subset_working))).trans (EventuallyEq.trans ?_ (e.localOp_ae P hc
      (e.allowed_zero P hc hu)).symm)
  exact .of_forall fun x => (Conjugation.expression_zero P (e.A i) (e.B i)
    s x (read S i (rep D hd d u) x) (fderiv ℝ (read S i (rep D hd d u)) x)
    (inputHessian S D hd d i u x)).symm

theorem on_support (hu : pair s u ∈ U) (hv : pair s v ∈ U) (hz : F (pair s v) = 0)
    (he : ∀ y ∉ (label S i).symm '' tsupport P.η, rep D hd d u y = rep D hd d v y) :
    F (pair s u) = P.source D hd d hc (e.localOp P hc ((s,0),u)) := by
  exact d.atlas.y_ext δ ((e.supported_on_ball P hu hv hz he (e.localOp_zero P hc hu)).trans
    (P.source_ae D hd d hc _).symm)

theorem changed_zero (s : ℝ) (u : D.core.XSpace δ) :
    e.changed P hc ((s,0),u) = F (pair s u) := residual_zero ..

theorem changed_smooth (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hu : pair s u ∈ U) :
    ContDiffAt ℝ ∞ (e.changed P hc) ((s,0),u) :=
  residual_smooth _ _ _ (hF.contDiffAt (hU.mem_nhds hu))
    ((e.localOp_smooth P hc).contDiffAt ((e.allowed_open P hc).mem_nhds (e.allowed_zero P hc hu)))

end Equation
end Curvature.Graph.Heights
