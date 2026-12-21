import Curvature.Graph.Heights.Translation.Weak
import Curvature.Graph.Heights.Conjugation.Basic

/-!
# Recovering the old slope and Hessian

These identities use the exact slot ordering of the conjugated
equation. After the row has been recovered, its correction cancels
the second derivative of the moving coordinates before both Hessian
inputs are composed with the inverse.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

open Conjugation (row adjusted inverse adjusted_apply)
set_option backward.isDefEq.respectTransparency false

theorem row_moved (hh : P.small h) (A : X → Slope) (x : X) :
    row P h x (P.movedFirst h A x) = A (P.move h x) := by
  ext1 v
  change A (P.move h x) (P.linear h x ((P.linear h x).inverse v)) = _
  rw [(P.invertible hh x).self_apply_inverse]

theorem adjusted_moved (hh : P.small h) (A : X → Slope) (H : X → Hess) (x : X) :
    adjusted P h x (P.movedFirst h A x) (P.movedSecond h A H x) = H (P.move h x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [adjusted_apply,P.movedSecond_apply,P.row_moved hh,inverse,
    (P.invertible hh x).self_apply_inverse,add_sub_cancel_right]

variable {f g : X → ℝ} {H U : X → Hess}

theorem recovered_slope (hh : P.small h) (hc : ContDiffOn ℝ 1 f P.O)
    (he : EqOn g (f ∘ P.move h) P.O) (hx : x ∈ P.O) :
    fderiv ℝ g x = P.movedFirst h (fderiv ℝ f) x :=
  (he.eventuallyEq_of_mem (P.O.isOpen.mem_nhds hx)).fderiv_eq.trans (P.moved_deriv hh hc hx)

theorem recovered_second (hh : P.small h)
    (hf : WeakTwo P.O 4 f (fderiv ℝ f) H) (hg : WeakTwo P.O 4 g (fderiv ℝ g) U)
    (he : EqOn g (f ∘ P.move h) P.O) :
    U =ᵐ[P.μ] P.movedSecond h (fderiv ℝ f) H := by
  have ha : g =ᵐ[P.μ] f ∘ P.move h :=
    (ae_restrict_mem P.O.isOpen.measurableSet).mono fun _ hx => he hx
  have hd := P.weak_pull hh hf
  have ht (i j) := (hg.hessian i j).eq_of_source (hd.hessian i j) ha
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (ht i)] with x hx
  exact Graph.axis_ext fun i => Graph.axis_ext (hx i)

end Curvature.Graph.Heights.Ball
