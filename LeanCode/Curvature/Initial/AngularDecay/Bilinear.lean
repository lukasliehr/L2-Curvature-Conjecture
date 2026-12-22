import Curvature.Initial.AngularDecay.Connection

/-!
# Bilinearity of the two second-derivative slots

Evaluate the differential of a linear-map-valued field before
applying it to the second vector. This keeps both slots linear,
including in the normal correction to the leaf connection.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private abbrev Endo := Ambient →L[ℝ] Ambient

private def differentiate (F : Phase) (g : Field) (w : Sphere)
    (x : Ambient) (M : Ambient → Endo) : Ambient →L[ℝ] Endo :=
  let P := F.projectionCLM g w x
  (fderivWithin ℝ M (F.S w) x).comp P +
    (Chart.christoffel (field g) x).bilinearComp P (M x)

private theorem differentiate_apply {g : Field} {x : Ambient} (hx : x ∈ F.S w)
    {M : Ambient → Endo} (hM : ContDiffOn ℝ ∞ M (F.S w)) (a b : Ambient) :
    differentiate F g w x M a b =
      F.vectorD g w (fun z => M z b) x (F.projection g w x a) := by
  let L : Endo →L[ℝ] Ambient := ContinuousLinearMap.apply ℝ Ambient b
  have he := L.hasFDerivAt.comp_hasFDerivWithinAt x
    ((hM.differentiableOn (by simp) _ hx).hasFDerivWithinAt)
  rw [Phase.vectorD,show (fun z => M z b) = L ∘ M from rfl,he.fderivWithin (F.unique w x hx)]
  rfl

open Parabolic.Graph (Data form_one)
namespace ArcChart

variable (B : ArcChart F w d)

variable (hg : Data 1 g k) (hs : S2 F)
include hg hs

include B in
theorem proj_smooth : ContDiffOn ℝ ∞ (fun x => F.projectionCLM g w x) (F.S w) := by
  have hn := ((B.normal hg hs).fixed hs).smooth
  have hm := ((B.metric hg).fixed hs).smooth
  have hl := ((Chart.flipOp (E := Ambient) (F := ℝ)).contDiff.comp_contDiffOn hm).clm_apply hn
  have hr := ((ContinuousLinearMap.smulRightL ℝ Ambient Ambient).contDiff.comp_contDiffOn hl).clm_apply hn
  exact (contDiffOn_const (c := ContinuousLinearMap.id ℝ Ambient)).sub hr

variable {B}

theorem Fixed.bilinear {V : Ambient → Ambient} {c : Ambient} (hV : B.Fixed V c)
    {x : Ambient} (hx : x ∈ F.S w) :
    ∃ A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient, ∀ u v, A u v = F.vectorPP g w V x u v := by
  let P := fun x => F.projectionCLM g w x
  let M := fun x => F.vectorDCLM g w x V
  let D := fun x => (M x).comp (P x)
  let A := differentiate F g w x D
  let R := differentiate F g w x P
  let C := ((ContinuousLinearMap.smulRightL ℝ Ambient Ambient).flip (F.N g w x)).comp
    (F.thetaForm g w x)
  have hp := B.proj_smooth hg hs
  have hm : ContDiffOn ℝ ∞ M (F.S w) := by
    have hc := ((B.symbols hg).fixed hs).smooth
    have ht := (Chart.flipOp (E := Ambient) (F := Ambient)).contDiff.comp_contDiffOn hc
    exact hV.differential.smooth.add (ht.clm_apply hV.smooth)
  have hd : ContDiffOn ℝ ∞ D (F.S w) := hm.clm_comp hp
  refine ⟨A - (ContinuousLinearMap.compL ℝ Ambient Ambient Ambient (M x)).comp
    (R + C),fun a b => ?_⟩
  change differentiate F g w x D a b -
    F.vectorD g w V x (differentiate F g w x P a b +
      F.theta g w x a b • F.N g w x) = _
  rw [differentiate_apply hx hd,differentiate_apply hx hp,Phase.vectorPP,B.tangent hg hs hx]
  rfl

end ArcChart
end Curvature.Initial.AngularDecay
