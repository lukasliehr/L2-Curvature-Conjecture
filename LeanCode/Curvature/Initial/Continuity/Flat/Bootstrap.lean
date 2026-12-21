import Curvature.Initial.Continuity.Flat.Agreement
import Curvature.Initial.Local.Rotation.Basic

/-!
# The lapse, fixed frame and low bootstrap inequalities

For `st:initial-cont:flat-start`, the original Cartesian frame
is evaluated at the image under the chosen constant orthogonal
transformation. The direction is its last column in those axes.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Flat
open Parabolic.Graph
open RicciCoordinates (form Mat)
open Sobolev (axis)

variable {c : ℝ} {g k : Field} {f dt : Label → ℝ} {S : WithTop ℝ}

namespace Collar
variable (H : Collar g k f dt)
include H

theorem low_zero (hp : Prefix (-1) f dt) : low (-1) hp.cap g f dt = 0 := by
  have he (w) (hw : w ∈ box (-1)) : a g f dt w - 1 = 0 := sub_eq_zero.mpr (H.unit_lapse hw)
  rw [low,leafSup_zero _ he,leafSup_zero _ (fun _ hw => H.grad_length hp.le_cap hw),
    bulk_zero hp _ he,bulk_zero hp _ (fun _ hw => H.tangent_length hp.le_cap hw),
    bulk_zero hp _ (fun _ hw => H.gauss_zero hw)]
  simp

theorem high_zero (hp : Prefix (-1) f dt) : high (-1) hp.cap g f dt = 0 :=
  bulk_zero hp _ (fun _ hw => H.theta_length hp.le_cap hw)

theorem phase_eq (hp : Prefix (-1) f dt) {x : Ambient} (hx : x ∈ region (-1) f) :
    phase 0 (times (-1)) f x = vertical x := by
  obtain ⟨w,hw,rfl⟩ := hx
  rw [hp.time.phase_apply hp.positive _ hw,zero_add,vertical_Φ]
  exact (H.height _ hw.1 w.2).symm

theorem frame_pair {Q : Mat 3} (hQ : Qᵀ * Q = 1) {ω : Ambient}
    (hω : euclideanOperator Q (axis 2) = ω) {g₀ : Field} (hg : Local.rotate Q g₀ = g)
    {w : Label} (hw : w ∈ box (-1)) (i : Fin 3) :
    let x := euclideanOperator Q (Φ f w)
    form (g₀ x) (euclideanOperator Q (Parabolic.Graph.normal g f w)) (frame (g₀ x) i) = ω i := by
  have hh : Qᵀ * g₀ (euclideanOperator Q (Φ f w)) * Q = 1 := by
    change Local.rotate Q g₀ (Φ f w) = _
    rw [hg,H.euclidean hw]
  have ht := mul_eq_one_comm.mp hQ
  have he : g₀ (euclideanOperator Q (Φ f w)) = 1 := by
    have hz := congrArg (fun M => Q * M * Qᵀ) hh
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ht,Matrix.one_mul,Matrix.mul_assoc,ht,
      Matrix.mul_one,Matrix.mul_one,ht] at hz
    exact hz
  dsimp only
  rw [he,frame_one,H.unit_normal hw,form_one]
  change ⟪euclideanOperator Q (axis 2),axis i⟫ = _
  rw [hω]
  simp [axis,EuclideanSpace.inner_single_right]

end Collar

theorem bootstrap (u : Incoming g k S) (D : Local.Prepared 1 g k)
    (hS : ((-1:ℝ) : WithTop ℝ) < S) {ε A : ℝ} (hA : 1 ≤ A) : Bootstrap u ε A (-1) := by
  have hb : (-1:ℝ) ∈ Icc (-2:ℝ) 2 := by norm_num
  have H := collar u D hS
  have hp := incoming_prefix u hb hS
  refine ⟨hA,hb,hS,?_,?_,(H.low_zero hp).trans_le bot_le,(H.high_zero hp).trans_le bot_le⟩
  · rintro ⟨s,y⟩ hw
    rw [slope_zero (H.height s hw.1),norm_zero]
    exact zero_le_one
  · intro w hw
    rw [H.unit_lapse hw]
    norm_num

end Curvature.Initial.Continuity.Flat
