import Curvature.Optical.Bootstrap.GraphPair.Inverse.Operators
import Curvature.Optical.Massive.Slice.Equation

/-!
# Distributional equations on the fixed lists

For `st:fd113-1:graph-pair` use the same local chart class for all L²
inputs. On a smooth representative both signs of the shift agree with
the classical expression, without assuming compact support.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models Shifted physical_as)
open Massive.Slice (half list list_ae)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

theorem list_injection {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 W₁) :
    L1Loc.injection (list (Hs.physical ha u)) = complexInjection a u :=
  physical_as ha u

theorem list_zero (u : L2Class 2 W₁) :
    complexInjection 0 ((Hs.zeroEquiv 2 W₁).symm u) = L1Loc.injection (list u) := by
  rw [← list_injection le_rfl,Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply]

private theorem fixed_weak (t : Time s) {d : ℂ}
    (S : Shifted block₁ (A.family.slice t) 0 1 d) (u : Hs 1 2 W₁) :
    L1Loc.injection (list (Hs.zeroEquiv 2 W₁ (S.e u))) =
      block₁.weakExpr (A.family.slice t).toPlane (list (Hs.physical zero_le_one u)) +
      d • L1Loc.injection (list (Hs.physical zero_le_one u)) := by
  rw [← Hs.physical_zero,list_injection,list_injection]
  exact S.equation u

theorem shift_weak (t : Time s) (u : Hs 1 2 W₁) :
    L1Loc.injection (list (shift A M t u)) =
      block₁.weakExpr (A.family.slice t).toPlane (list (Hs.physical zero_le_one u)) +
      Complex.I • L1Loc.injection (list (Hs.physical zero_le_one u)) :=
  fixed_weak A t (M t).plus u

theorem inverse_weak (t : Time s) (v : L2Class 2 W₁) :
    let u := Hs.physical zero_le_one ((shift A M t).symm v)
    block₁.weakExpr (A.family.slice t).toPlane (list u) +
      Complex.I • L1Loc.injection (list u) = L1Loc.injection (list v) := by
  dsimp only
  rw [← shift_weak,ContinuousLinearEquiv.apply_symm_apply]

theorem minus_weak (t : Time s) (u : Hs 1 2 W₁) :
    L1Loc.injection (list (minus A M t u)) =
      block₁.weakExpr (A.family.slice t).toPlane (list (Hs.physical zero_le_one u)) +
      (-Complex.I) • L1Loc.injection (list (Hs.physical zero_le_one u)) :=
  fixed_weak A t (M t).minus u

theorem halfShift_weak (t : Time s) (u : Hs (1/2) 2 W₁) :
    complexInjection (-(1/2)) (halfShift A M t u) =
      block₁.weakExpr (A.family.slice t).toPlane (list (Hs.physical half.1.le u)) +
      Complex.I • L1Loc.injection (list (Hs.physical half.1.le u)) := by
  rw [list_injection]
  exact (M t).halfPlus.equation u

theorem halfInverse_weak (t : Time s) (f : Hs (-(1/2)) 2 W₁) :
    let u := Hs.physical half.1.le ((halfShift A M t).symm f)
    block₁.weakExpr (A.family.slice t).toPlane (list u) +
      Complex.I • L1Loc.injection (list u) = complexInjection (-(1/2)) f := by
  dsimp only
  rw [← halfShift_weak,ContinuousLinearEquiv.apply_symm_apply]

private theorem fixed_smooth (t : Time s) {d : ℂ} {v w : L2Class 2 W₁} {u : X → W₁}
    (hw : L1Loc.injection (list w) = block₁.weakExpr (A.family.slice t).toPlane (list v) +
      d • L1Loc.injection (list v)) (hu : ContDiff ℝ ∞ u) (he : ⇑v =ᵐ[volume] u) :
    ⇑w =ᵐ[volume] fun x => block₁.expr (A.family.slice t).toPlane u x + d • u x := by
  have hv : list v = L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable :=
    L1Loc.ext ((list_ae v).trans (he.trans (L1Loc.repr_ofFunction ℂ _).symm))
  rw [hv,block₁.weakExpr_smooth _ hu,← map_smul,← map_add] at hw
  refine (list_ae w).symm.trans ?_
  rw [L1Loc.injection_injective hw]
  exact (L1Loc.repr_add _ _).trans ((L1Loc.repr_ofFunction ℂ _).add
    ((L1Loc.repr_smul _ _).trans ((L1Loc.repr_ofFunction ℂ _).const_smul d)))

theorem shift_smooth (t : Time s) {v : Hs 1 2 W₁} {u : X → W₁}
    (hu : ContDiff ℝ ∞ u) (he : ⇑(Hs.physical zero_le_one v) =ᵐ[volume] u) :
    ⇑(shift A M t v) =ᵐ[volume]
      fun x => block₁.expr (A.family.slice t).toPlane u x + Complex.I • u x :=
  fixed_smooth A t (shift_weak A M t v) hu he

theorem minus_smooth (t : Time s) {v : Hs 1 2 W₁} {u : X → W₁}
    (hu : ContDiff ℝ ∞ u) (he : ⇑(Hs.physical zero_le_one v) =ᵐ[volume] u) :
    ⇑(minus A M t v) =ᵐ[volume]
      fun x => block₁.expr (A.family.slice t).toPlane u x + (-Complex.I) • u x :=
  fixed_smooth A t (minus_weak A M t v) hu he

end Curvature.Optical.Bootstrap.GraphPair
