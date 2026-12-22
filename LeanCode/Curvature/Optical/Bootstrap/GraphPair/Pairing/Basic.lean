import Curvature.Optical.Bootstrap.GraphPair.Inverse.Operators

/-!
# The two area pairings on the fixed lists

Step 3 of `st:fd113-1:graph-pair`. Both pairings are complex linear
in the input and conjugate linear in the test. Use real continuous
linear maps to integrate and differentiate along real time.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models read unread_ae)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁
local notation "P" => A.family.slice

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def firstInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : E →L[ℝ] E →L[ℝ] ℂ := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun x y => ⟪y,x⟫_ℂ)
    (fun x z y => inner_add_right y x z)
    (fun r x y => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r x,inner_smul_real_right])
    (fun x y z => inner_add_left y z x)
    (fun r x y => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r y,inner_smul_real_left])
  refine B.mkContinuous₂ 1 fun x y => ?_
  exact (norm_inner_le_norm y x).trans_eq (by rw [one_mul,mul_comm])

def dual (t : Time s) : X₂ →L[ℝ] V →L[ℝ] ℂ :=
  let R := (read (W := W₁) (P t)).symm.toContinuousLinearMap
  (firstInner _).bilinearComp (R.restrictScalars ℝ)
    ((R.comp (minus A M t).toContinuousLinearMap).restrictScalars ℝ)

def pivot (t : Time s) : X₂ →L[ℝ] V →L[ℝ] ℂ :=
  let R := (read (W := W₁) (P t)).symm.toContinuousLinearMap
  (firstInner _).bilinearComp (R.restrictScalars ℝ)
    ((R.comp (Hs.physical zero_le_one)).restrictScalars ℝ)

theorem dual_apply (t : Time s) (z : X₂) (φ : V) :
    dual A M t z φ = ⟪(read (P t)).symm (minus A M t φ),(read (P t)).symm z⟫_ℂ := rfl

theorem pivot_inner (t : Time s) (z : X₂) (φ : V) :
    pivot A t z φ = ⟪(read (P t)).symm (Hs.physical zero_le_one φ),(read (P t)).symm z⟫_ℂ := rfl

theorem pivot_apply (t : Time s) (z : X₂) (φ : V) :
    pivot A t z φ = ∫ x, A.setting.J (t,x) • ⟪Hs.physical zero_le_one φ x,z x⟫_ℂ := by
  rw [pivot_inner,L2.inner_def]
  change (∫ x, ⟪(read (P t)).symm (Hs.physical zero_le_one φ) x,(read (P t)).symm z x⟫_ℂ
    ∂(volume : Measure X).withDensity (fun x => ENNReal.ofReal ((P t).J x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (P t).toPlane.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [(P t).plane.ae_iff.mp (unread_ae (P t) (Hs.physical zero_le_one φ)),
    (P t).plane.ae_iff.mp (unread_ae (P t) z)] with x hx hz
  rw [hx,hz,ENNReal.toReal_ofReal ((P t).J_pos x).le]
  rfl

end Curvature.Optical.Bootstrap.GraphPair
