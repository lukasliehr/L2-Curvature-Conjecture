import Curvature.Initial.Continuity.GeometricRotation.Slots

/-!
# Transport of Ricci and the covariant tensor derivative

In `st:initial-cont:setting`, the fixed change of axes acts on the
direction of differentiation and on both slots of the two-form.
The Christoffel terms transform like the ordinary derivative because
the coordinate change is linear.
-/

open Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.GeometricRotation
open Parabolic.Graph (Ambient Field)
open RicciCoordinates (Mat field field_regular)
open Local (rotate rotate_smooth form_rotate)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {g k : Field}
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) (hk : ContDiff ℝ ∞ k)
local notation "L" => euclideanOperator Q

theorem tensor (Q : Mat 3) (k : Field) (x v w : Ambient) :
    field (rotate Q k) x v w = field k (euclideanOperator Q x)
      (euclideanOperator Q v) (euclideanOperator Q w) :=
  form_rotate Q k x v w

include hk in
theorem derivative (Q : Mat 3) (x u v w : Ambient) :
    fderiv ℝ (field (rotate Q k)) x u v w =
      fderiv ℝ (field k) (euclideanOperator Q x) (euclideanOperator Q u)
        (euclideanOperator Q v) (euclideanOperator Q w) := by
  have hs := (contDiffOn_univ.mp (field_regular (rotate_smooth Q hk).contDiffOn)).differentiable
    (by simp) x
  have ht := (contDiffOn_univ.mp (field_regular hk.contDiffOn)).differentiable
    (by simp) (euclideanOperator Q x)
  have ha := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hs.hasFDerivAt v) w
  have hb := (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval ht.hasFDerivAt
    (euclideanOperator Q v)) (euclideanOperator Q w)).comp x (euclideanOperator Q).hasFDerivAt
  have he : (fun y => field (rotate Q k) y v w) =
      (fun y => field k y (euclideanOperator Q v) (euclideanOperator Q w)) ∘ euclideanOperator Q :=
    funext fun y => tensor Q k y v w
  rw [he] at ha
  exact DFunLike.congr_fun (ha.unique hb) u

include hQ hg hp in
theorem ricci (x v w : Ambient) :
    Chart.ricci (field (rotate Q g)) x v w = Chart.ricci (field g) (L x) (L v) (L w) := by
  have h := (Rotation.pullback hQ hg hp).ricci_map (mem_univ x) v w
  rwa [ContinuousLinearMap.fderiv] at h

include hQ hg hp hk in
theorem covariant (x u v w : Ambient) :
    Chart.formD (field (rotate Q g)) (field (rotate Q k)) x u v w =
      Chart.formD (field g) (field k) (L x) (L u) (L v) (L w) := by
  have hs := (contDiffOn_univ.mp (field_regular (rotate_smooth Q hk).contDiffOn)).differentiable
    (by simp) x
  have ht := (contDiffOn_univ.mp (field_regular hk.contDiffOn)).differentiable (by simp) (L x)
  rw [Chart.formD_apply hs,Chart.formD_apply ht,derivative hk,tensor,tensor,
    Rotation.christoffel hQ hg hp,Rotation.christoffel hQ hg hp]

include hQ hp

theorem tensor_length (k : Field) (x : Ambient) :
    tensorLength (rotate Q g) (rotate Q k) x = tensorLength g k (L x) := by
  simp only [tensorLength,tensor]
  exact bilinear hQ (hp _) (field k (L x))

include hg

theorem ricci_length (x : Ambient) :
    ricciLength (rotate Q g) x = ricciLength g (L x) := by
  simp only [ricciLength,ricci hQ hg hp]
  exact bilinear hQ (hp _) (Chart.ricci (field g) (L x))

include hk in
theorem derivative_length (x : Ambient) :
    derivativeLength (rotate Q g) (rotate Q k) x = derivativeLength g k (L x) := by
  unfold derivativeLength
  rw [show Chart.formD (field (rotate Q g)) (field (rotate Q k)) x =
    (fun u v w => Chart.formD (field g) (field k) (L x) (L u) (L v) (L w)) from
    funext fun u => funext fun v => funext fun w => covariant hQ hg hp hk x u v w]
  unfold Chart.formD
  exact trilinear hQ (hp (L x)) (Chart.covDeriv (Chart.christoffel (field g))
    ((Chart.covTwo (E := Ambient)) ∘ field k) (L x))

end Curvature.Initial.Continuity.GeometricRotation
