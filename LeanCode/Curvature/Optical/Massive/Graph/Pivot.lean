import Curvature.Optical.Massive.Graph.Inputs
import Curvature.Sharp.Frame.Pivot
import Curvature.Sobolev.OrderZero

/-!
# Complex area and chart pivots

For `st:fd110-1:graph`, read and write area L² classes using the
uniform density bounds on a small slice. The same representatives
determine the local distributions in the chart. The order-zero
Fourier realization is exactly the chart pivot.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sharp.Frame (leaf_two)
open Sharp.Frame.Pivot (transfer transfer_ae transfer_bound)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [r : NormedSpace ℝ W]
    {C₀ h η : ℝ} (P : Small C₀ h η)

local notation "V" => Area P.toPlane W

def read : V ≃L[ℂ] L2Class 2 W := by
  let f : V →L[ℝ] L2Class 2 W :=
    transfer P.plane.volume_ac (Real.sqrt_nonneg 2) (fun u => (leaf_two P.plane u).2)
  let g : L2Class 2 W →L[ℝ] V :=
    transfer (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg 2)
      (fun u => (leaf_two P.plane u).1)
  have he (u) : ⇑(f u) =ᵐ[volume] u := transfer_ae _ _ _ _
  have hd (v) : ⇑(g v) =ᵐ[P.area] v := transfer_ae _ _ _ _
  exact {
    toFun := f
    map_add' := map_add f
    map_smul' c u := by
      apply Lp.ext
      refine (he (c • u)).trans (EventuallyEq.trans (P.plane.ae_iff.mp (Lp.coeFn_smul c u)) ?_)
      exact ((he u).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm
    invFun := g
    left_inv u := Lp.ext ((hd (f u)).trans (P.plane.ae_iff.mpr (he u)))
    right_inv v := Lp.ext ((he (g v)).trans (P.plane.ae_iff.mp (hd v)))
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

theorem read_ae (u : V) : ⇑(read P u) =ᵐ[volume] u :=
  transfer_ae P.plane.volume_ac (Real.sqrt_nonneg 2) (fun f => (leaf_two P.plane f).2) u

theorem unread_ae (v : L2Class 2 W) : ⇑((read P).symm v) =ᵐ[P.area] v :=
  transfer_ae (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg 2)
    (fun f => (leaf_two P.plane f).1) v

theorem read_le (u : V) : ‖read P u‖ ≤ 2 * ‖u‖ :=
  (transfer_bound P.plane.volume_ac (Real.sqrt_nonneg 2) (fun f => (leaf_two P.plane f).2) u).trans
    (mul_le_mul_of_nonneg_right (by norm_num : √2 ≤ 2) (norm_nonneg _))

theorem unread_le (v : L2Class 2 W) : ‖(read P).symm v‖ ≤ 2 * ‖v‖ :=
  (transfer_bound (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg 2)
    (fun f => (leaf_two P.plane f).1) v).trans
    (mul_le_mul_of_nonneg_right (by norm_num : √2 ≤ 2) (norm_nonneg _))

variable [CompleteSpace W]

def zero : V ≃L[ℂ] Hs 0 2 W :=
  (read P).trans (Hs.zeroEquiv 2 W).symm.toContinuousLinearEquiv

theorem zero_read (u : V) : Hs.physical le_rfl (zero P u) = read P u := by
  rw [Hs.physical_zero]
  exact (Hs.zeroEquiv 2 W).apply_symm_apply _

theorem zero_le (u : V) : ‖zero P u‖ ≤ 2 * ‖u‖ :=
  ((Hs.zeroEquiv 2 W).symm.norm_map _).trans_le (read_le P u)

theorem unzero_le (u : Hs 0 2 W) : ‖(zero P).symm u‖ ≤ 2 * ‖u‖ :=
  (unread_le P ((Hs.zeroEquiv 2 W) u)).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem zero_local (u : V) : physical le_rfl (zero P u) = localClass P.leaf u := by
  apply L1Loc.ext
  refine (physical_ae le_rfl _).trans ?_
  rw [zero_read]
  exact (read_ae P u).trans (localClass_ae P.leaf u).symm

theorem zero_injection [IsScalarTower ℝ ℂ W] (u : V) :
    complexInjection 0 (zero P u) = L1Loc.injection (localClass P.leaf u) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  rw [← physical_injection le_rfl,zero_local]

def write {s : ℝ} (hs : 0 ≤ s) : Hs s 2 W →L[ℂ] V :=
  (read P).symm.toContinuousLinearMap.comp (Hs.physical hs)

theorem write_le {s : ℝ} (hs : 0 ≤ s) (u : Hs s 2 W) : ‖write P hs u‖ ≤ 2 * ‖u‖ :=
  (unread_le P _).trans (mul_le_mul_of_nonneg_left (Hs.physical_norm_le hs u) (by norm_num))

theorem write_read {s : ℝ} (hs : 0 ≤ s) (u : Hs s 2 W) :
    read P (write P hs u) = Hs.physical hs u :=
  (read P).apply_symm_apply _

theorem write_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (write (W := W) P hs) :=
  (read P).symm.injective.comp (Hs.physical_injective hs)

theorem write_local {s : ℝ} (hs : 0 ≤ s) (u : Hs s 2 W) :
    localClass P.leaf (write P hs u) = physical hs u := by
  apply L1Loc.ext
  refine (localClass_ae P.leaf _).trans ((read_ae P _).symm.trans ?_)
  rw [write_read]
  exact (physical_ae hs u).symm

theorem physical_as [IsScalarTower ℝ ℂ W] {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 W) :
    L1Loc.injection (physical ha u) = complexInjection a u := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  exact physical_injection ha u

theorem physical_dense [IsScalarTower ℝ ℂ W] {s : ℝ} (hs : 0 ≤ s) :
    Dense {z : Hs s 2 W | ∃ u : X → W, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ⇑(Hs.physical hs z) =ᵐ[volume] u} := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  refine (Hs.dense_compact_physical s 2).mono ?_
  rintro z ⟨u,hk,rfl⟩
  refine ⟨u,u.smooth ⊤,hk,?_⟩
  rw [Hs.physical_ofSchwartz]
  exact u.coeFn_toLp 2 volume

end Curvature.Optical.Massive.Graph
