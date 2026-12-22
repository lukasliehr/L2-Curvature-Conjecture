import Curvature.Optical.NormalRays.Existence
import Curvature.Optical.NormalRays.Momentum.Differential
import Curvature.Optical.NormalRays.Uniqueness

/-!
# Momentum of a phase on the signed rays

Lemma `st:fd031-1:phase-momentum`. Along a fixed ray the phase
gradient solves the comparison equation wherever it is nonzero.
The ray momentum is a second solution that stays nonzero. Local
uniqueness at their coincidences propagates equality across the
whole time interval of the phase.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space)
open Slab (side)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family}
    (hu : D.Phase σ I u) (R : D.Rays σ) {t : ℝ} (ht : t ∈ I) (y : Space) (w : Sphere)

include hu ht

theorem Phase.momentum_along (hn : momentum u t (R.F (t,y,w)) w ≠ 0) :
    HasDerivWithinAt (fun r => momentum u r (R.F (r,y,w)) w)
      (R.comparisonField u y w (t,momentum u t (R.F (t,y,w)) w)) I t := by
  obtain ⟨L,hL,h⟩ := hu.momentum_transport ht hn
  let x := R.F (t,y,w)
  let p := momentum u t x w
  have hd : HasFDerivWithinAt (fun v => momentum u t v w) (L.comp (ContinuousLinearMap.inr ℝ ℝ Space))
      univ x :=
    hL.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasFDerivWithinAt
      (fun _ _ => ⟨ht,mem_univ _⟩)
  have hm : MapsTo (fun r => (r,R.F (r,y,w))) I (side I Space) := fun _ hr => ⟨hr,mem_univ _⟩
  have hx := (R.position t (hu.window.subset ht) y w).mono hu.window.subset
  refine (hL.comp_hasDerivWithinAt t ((hasDerivAt_id' t).hasDerivWithinAt.prodMk hx) hm).congr_deriv ?_
  change L (1,-D.Hp σ t x (R.P (t,y,w))) = D.Hx σ t x p +
    fderiv ℝ (fun v => momentum u t v w) x (D.Hp σ t x p - D.Hp σ t x (R.P (t,y,w)))
  change L (1,-D.Hp σ t x p) = D.Hx σ t x p at h
  rw [← h,(hd.hasFDerivAt univ_mem).fderiv,ContinuousLinearMap.comp_apply,← map_add]
  simp [sub_eq_add_neg]

theorem Phase.ray_momentum : momentum u t (R.F (t,y,w)) w = R.P (t,y,w) := by
  let X := fun r => R.F (r,y,w)
  let P := fun r => R.P (r,y,w)
  let Z := fun r => momentum u r (X r) w
  have hx : ContinuousOn X I :=
    fun r hr => ((R.position r (hu.window.subset hr) y w).mono hu.window.subset).continuousWithinAt
  have hp : ContinuousOn P I :=
    fun r hr => ((R.momentum r (hu.window.subset hr) y w).mono hu.window.subset).continuousWithinAt
  have hz : ContinuousOn Z I :=
    (momentum_smooth hu.smooth w).smooth.continuousOn.comp
      (continuousOn_id.prodMk hx) (fun _ hr => ⟨hr,mem_univ _⟩)
  have h₀ : Z 0 = P 0 := by
    unfold Z X P momentum
    rw [R.initialF,hu.initial,R.initialP]
    rfl
  refine eq_of_germ hu.window hz hp h₀ (R.comparisonField u y w)
    (fun _ hr => R.comparisonField_germ u y w hu hr)
    (fun _ hr hn => hu.momentum_along R hr y w hn) ?_
    (fun r hr => R.nonzero r (hu.window.subset hr) y w) ht
  intro r hr
  refine ((R.momentum r (hu.window.subset hr) y w).mono hu.window.subset).congr_deriv ?_
  simp [P,Rays.comparisonField]

end Curvature.Optical.NormalData
