import Curvature.Initial.Incoming.Slots

/-!
# Covariant derivatives on the graph region

The chart extends past both endpoint leaves. The derivative
within the region therefore equals the ambient derivative of
the extended field, in all three coordinate directions.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

namespace Slots
open FirstOrder.Tensor (Word Slot Array TField component ortho change entry values cov gamma ordinary
  length length_sq derivSize derivSize_sq)
open Continuity (frame invRoot norm₂ norm₃)
open Curvature.Tensor (act_apply covar_apply)
open Sobolev (sum_coord_axis)

variable {b : ℝ} {g : Field} {f dt : Label → ℝ} {x : Ambient}
    (h : GraphMeasures.Data b g f dt) (hx : x ∈ region b f)
    {A : Ambient → Covector} {T : Ambient → Form}

def derivative (g : Field) (T : Ambient → Form) (x u : Ambient) : Form :=
  let L := Chart.christoffel (field g) x u
  fderiv ℝ T x u - ((T x).comp L + ((T x).flip.comp L).flip)

theorem derivative_apply (hT : DifferentiableAt ℝ T x) (g : Field) (u v z : Ambient) :
    derivative g T x u v z = Chart.formD (field g) T x u v z := by
  rw [Chart.formD_apply hT]
  rfl

theorem smooth_one (hA : ∀ x ∈ region b f, ContDiffAt ℝ (∞:ℕ∞ω) A x) :
    FirstOrder.Tensor.Smooth b f (oneField A) := by
  intro i x hx
  exact ⟨_,(hA x hx).clm_apply (contDiffAt_const (c := axis (i.2.2 0))),.rfl⟩

theorem smooth_two (hT : ∀ x ∈ region b f, ContDiffAt ℝ (∞:ℕ∞ω) T x) :
    FirstOrder.Tensor.Smooth b f (twoField T) := by
  intro i x hx
  exact ⟨_,((hT x hx).clm_apply (contDiffAt_const (c := axis (i.2.2 0)))).clm_apply
    (contDiffAt_const (c := axis (i.2.2 1))),.rfl⟩

include h hx

theorem cov_one (hA : DifferentiableAt ℝ A x) (u : Ambient) :
    cov b g f (oneField A) x u = one (Chart.oneFormD (field g) A x u) := by
  funext l
  ext I J
  have hd := Chart.hasFDerivAt_eval hA.hasFDerivAt (axis (J 0))
  have he : ordinary b f (oneField A) x u l I J = fderiv ℝ A x u (axis (J 0)) :=
    DFunLike.congr_fun (hd.hasFDerivWithinAt.fderivWithin (FirstOrder.Tensor.unique h x hx)) u
  rw [cov,covar_apply,he,Fin.sum_univ_zero,add_zero,Fin.sum_univ_one]
  change _ = Chart.oneFormD (field g) A x u (axis (J 0))
  rw [Chart.oneFormD_apply,one_eval (A x)]
  simp only [oneField,one,Matrix.of_apply,Function.update_self]
  rfl

theorem cov_two (hT : DifferentiableAt ℝ T x) (u : Ambient) :
    cov b g f (twoField T) x u = two (derivative g T x u) := by
  funext l
  ext I J
  have hd := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hT.hasFDerivAt (axis (J 0))) (axis (J 1))
  have he : ordinary b f (twoField T) x u l I J = fderiv ℝ T x u (axis (J 0)) (axis (J 1)) :=
    DFunLike.congr_fun (hd.hasFDerivWithinAt.fderivWithin (FirstOrder.Tensor.unique h x hx)) u
  rw [cov,covar_apply,he,Fin.sum_univ_zero,add_zero,Fin.sum_univ_two]
  change _ = derivative g T x u (axis (J 0)) (axis (J 1))
  rw [derivative_apply hT,Chart.formD_apply hT]
  have ha (v : Ambient) :
      T x v (axis (J 1)) = ∑ i, v i * T x (axis i) (axis (J 1)) :=
    one_eval ((T x).flip (axis (J 1))) v
  rw [ha (Chart.christoffel (field g) x u (axis (J 0))),one_eval (T x (axis (J 0)))]
  simp [twoField,two,gamma]

theorem deriv_one (hA : DifferentiableAt ℝ A x) :
    derivSize b g f (oneField A) x =
      norm₂ (g x) (fun u z => Chart.oneFormD (field g) A x u z) := by
  rw [derivSize,norm₂]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [cov_one h hx hA,length_one,covectorLength,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem deriv_two (hT : DifferentiableAt ℝ T x) :
    derivSize b g f (twoField T) x = norm₃ (g x) (Chart.formD (field g) T x) := by
  rw [derivSize,norm₃]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [cov_two h hx hT,length_two,norm₂,Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [derivative_apply hT]

end Slots
end Curvature.Initial.Incoming
