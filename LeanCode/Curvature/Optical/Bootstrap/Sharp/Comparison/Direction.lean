import Curvature.Optical.Bootstrap.Sharp.Comparison.Decode

/-!
# A weak product rule for the inverse of the moving frame

For `st:a16-sharp:main`, test each component against the smooth
coefficients of the inverse frame. The connection is computed only
on the smooth tensors obtained from constant lists. Their coordinate
derivatives cancel the correction in the list equation.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab openSlab)
open Sharp.Frame (basis components ListSpace Word SlabField Smooth)
open Sobolev (HasWeakDeriv hasWeakDeriv_of_contDiffOn)
open Heat (Profiles)
open Planar (WeakDirection action Mat)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {q : ℕ} {z : PlaneEvent}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "D" => Planar.strip s
local notation "V" => ListSpace (0+q)
local notation "U" => openSlab s

theorem replace_target {F G G' : SlabField 0 q} {w : PlaneEvent} {Γ : PlaneEvent → Mat}
    (hw : WeakDirection volume U w Γ F G) (he : EqOn G G' D) :
    WeakDirection volume U w Γ F G' := by
  intro i j
  refine (hw i j).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (U).isOpen.measurableSet] with z hz
  rw [he (Planar.open_subset hz)]

theorem decode_direction {w : PlaneEvent} {Γ : PlaneEvent → Mat}
    (B : PlaneEvent → V →ₗ[ℝ] V)
    (hc : ∀ c : V, WeakDirection volume U w Γ (fun z => inverseFrame A q z c)
      (fun z => inverseFrame A q z (-(B z c))))
    {u v : PlaneEvent → V}
    (hw : HasWeakDeriv volume U [w] u (fun z => v z + B z (u z))) :
    WeakDirection volume U w Γ (decode A u) (decode A v) := by
  letI : (volume : Measure PlaneEvent).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  intro I J
  let b := EuclideanSpace.basisFun (Word (0+q)) ℝ
  let L := coordinate A I J
  let R (z : PlaneEvent) : V →ₗ[ℝ] ℝ :=
    ((LinearMap.proj (I,J)).comp (Tensor.components basis 0 q).toLinearMap).comp
      (((inverseFrame A q z).comp (-B z)) - (action (Γ z) 0 q).comp (inverseFrame A q z))
  have hl (c : V) : ContDiffOn ℝ ∞ (fun z => L z c) U :=
    (coordinate_smooth A I J c).mono Planar.open_subset
  have he (k) : ∀ᵐ z ∂volume.restrict (U : Set PlaneEvent),
      fderiv ℝ (fun y => L y (b k)) z w = R z (b k) :=
    (hasWeakDeriv_of_contDiffOn ((hl (b k)).of_le (by simp)) w).unique (hc (b k) I J)
  have hp (k) := (hw.postcomp (EuclideanSpace.proj k : V →L[ℝ] ℝ)).mul_cutoff (hl (b k))
  have hh := HasWeakDeriv.finset_sum Finset.univ (fun k _ => hp k)
  refine hh.congr (.of_forall fun z => expand (L z) (u z)) ?_
  filter_upwards [ae_all_iff.mpr he] with z hz
  change (∑ k, (L z (b k) • (v z + B z (u z)) k +
    fderiv ℝ (fun y => L y (b k)) z w • u z k)) = _
  simp only [hz,Finset.sum_add_distrib]
  rw [expand,expand]
  simp only [R,L,coordinate,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearEquiv.coe_coe,LinearMap.proj_apply,decode,map_add,map_neg,map_sub,Pi.sub_apply]
  abel

theorem parallel (c : V) (hz : z ∈ D) :
    A.planar.Dt (fun y => inverseFrame A q y c) z = 0 := by
  let F := fun y => inverseFrame A q y c
  have ht := A.planar.components_time (inverseFrame_smooth A c) hz.1 z.2
  have he : HasDerivWithinAt (fun t => A.planar.entries F (t,z.2)) 0 (Icc 0 s) z.1 :=
    (hasDerivWithinAt_const z.1 (Icc 0 s) c).congr_of_mem
      (fun _ hm => inverseFrame_apply A (ClosedData.mem hm) c) hz.1
  apply (components (A.planar.e z.1 z.2) 0 q).injective
  rw [map_zero]
  have hu := uniqueDiffOn_Icc A.duration _ hz.1
  exact (ht.derivWithin hu).symm.trans (he.derivWithin hu)

theorem weak_time {u v : PlaneEvent → V} (hu : Hodge.WeakTime s u v) :
    Planar.WeakTime s A.planar.B (decode A u) (decode A v) := by
  apply decode_direction A (fun _ => 0)
  · intro c
    refine replace_target (A.planar.weakTime_classical (inverseFrame_smooth A c)) ?_
    intro y hy
    simp only [parallel A c hy,LinearMap.zero_apply,neg_zero,map_zero]
  simpa only [LinearMap.zero_apply,add_zero] using! hu

end Curvature.Optical.Bootstrap.SharpEstimate
