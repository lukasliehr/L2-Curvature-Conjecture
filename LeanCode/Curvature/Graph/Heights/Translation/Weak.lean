import Curvature.Graph.Heights.Translation.Inverse
import Curvature.Graph.WeakCoordinates

/-!
# Weak derivatives of the translated height increment

Express the Hessian as a bilinear map throughout, including the
product of the old gradient and the second derivative of the
translation. Only the local chart formula uses the diffeomorphism.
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

variable {f : X → ℝ} {H : X → Hess}

def movedFirst (h : X) (A : X → Slope) (x : X) :=
  (A (P.move h x)).comp (P.linear h x)

def movedSecond (h : X) (A : X → Slope) (H : X → Hess) (x : X) : Hess :=
  let L := P.linear h x
  ((ContinuousLinearMap.compL ℝ X X ℝ).flip L).comp ((H (P.move h x)).comp L) +
    ((ContinuousLinearMap.compL ℝ X X ℝ) (A (P.move h x))).comp (P.secondMap h x)

theorem movedSecond_apply (h : X) (A : X → Slope) (H : X → Hess) (x v w : X) :
    P.movedSecond h A H x v w =
      H (P.move h x) (P.linear h x v) (P.linear h x w) + A (P.move h x) (P.secondMap h x v w) :=
  rfl

theorem weak_pull (hh : P.small h) (hf : WeakTwo P.O 4 f (fderiv ℝ f) H) :
    WeakTwo P.O 4 (f ∘ P.move h) (P.movedFirst h (fderiv ℝ f))
      (P.movedSecond h (fderiv ℝ f) H) :=
  Graph.WeakTwo.comp (P := P.change hh) hf (by norm_num)
    (P.move_smooth h).contDiffOn ((P.smooth_undo hh).of_le (by simp)).contDiffOn

theorem moved_smooth (hh : P.small h) (hf : ContDiffOn ℝ 1 f P.O) :
    ContDiffOn ℝ 1 (f ∘ P.move h) P.O :=
  hf.comp ((P.move_smooth h).of_le (by simp)).contDiffOn (fun _ hx => P.mem_move hh hx)

theorem moved_deriv (hh : P.small h) (hf : ContDiffOn ℝ 1 f P.O) (hx : x ∈ P.O) :
    fderiv ℝ (f ∘ P.move h) x = P.movedFirst h (fderiv ℝ f) x :=
  fderiv_comp x ((hf.contDiffAt (P.O.isOpen.mem_nhds (P.mem_move hh hx))).differentiableAt
    one_ne_zero) ((P.move_smooth h).differentiable (by simp) x)

def increment (h : X) (f : X → ℝ) := f ∘ P.move h - f

theorem increment_off (h : X) (f : X → ℝ) (hx : x ∉ tsupport P.η) :
    P.increment h f x = 0 := by
  rw [increment,Pi.sub_apply,Function.comp_apply,P.move_off h hx,sub_self]

theorem increment_smooth (hh : P.small h) (hf : ContDiffOn ℝ 1 f P.O) :
    ContDiffOn ℝ 1 (P.increment h f) P.O := (P.moved_smooth hh hf).sub hf

theorem increment_deriv (hh : P.small h) (hf : ContDiffOn ℝ 1 f P.O) (hx : x ∈ P.O) :
    fderiv ℝ (P.increment h f) x = P.movedFirst h (fderiv ℝ f) x - fderiv ℝ f x := by
  have hx' := P.O.isOpen.mem_nhds hx
  rw [increment,fderiv_sub (((P.moved_smooth hh hf).contDiffAt hx').differentiableAt one_ne_zero)
    ((hf.contDiffAt hx').differentiableAt one_ne_zero),P.moved_deriv hh hf hx]

theorem increment_weak (hh : P.small h) (hc : ContDiffOn ℝ 1 f P.O)
    (hf : WeakTwo P.O 4 f (fderiv ℝ f) H) :
    WeakTwo P.O 4 (P.increment h f) (fderiv ℝ (P.increment h f))
      (P.movedSecond h (fderiv ℝ f) H - H) := by
  have hp := P.weak_pull hh hf
  refine ⟨WeakOne.classical (P.increment_smooth hh hc),fun i j K hK hk =>
    (hp.second i j K hK hk).sub (hf.second i j K hK hk),fun i j => ?_⟩
  have he := (hp.hessian i j).add ((hf.hessian i j).smul (-1))
  simpa only [increment,Pi.sub_apply,sub_apply,neg_smul,one_smul,
    sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using! he

end Curvature.Graph.Heights.Ball
