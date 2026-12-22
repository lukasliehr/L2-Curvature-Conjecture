import Curvature.Optical.GoodRows.Linear

/-!
# Factoring the good rows through the null data

For `st:first-optical:fixed-k:weyl`, the kernel bound makes the
three evaluations independent of the chosen preimage.
-/

open Module
noncomputable section

namespace Curvature.Optical.GoodRows

open Bel (value)
open Bel.Null (Index outgoing incoming axis)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V}
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (i : Index) (Z Y : V)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private def preimage (x : LinearMap.range (channels hb)) : weyl hb :=
  (LinearMap.mem_range.mp x.property).choose

private theorem image_preimage (x : LinearMap.range (channels hb)) :
    channels hb (preimage hb x) = x.val :=
  (LinearMap.mem_range.mp x.property).choose_spec

theorem rows_eq {F G : weyl hb} (he : channels hb F = channels hb G) :
    rows hb i Z Y F = rows hb i Z Y G := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact LinearMap.mem_ker.mp (ker_le hb i Z Y (LinearMap.mem_ker.mpr
    ((map_sub (channels hb) _ _).trans (sub_eq_zero.mpr he))))

def onImage : LinearMap.range (channels hb) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun x := rows hb i Z Y (preimage hb x)
  map_add' x y := by
    rw [← map_add]
    apply rows_eq
    rw [image_preimage,map_add,image_preimage,image_preimage]
    rfl
  map_smul' c x := by
    rw [RingHom.id_apply,← map_smul]
    apply rows_eq
    rw [image_preimage,map_smul,image_preimage]
    rfl

theorem onImage_apply (F : weyl hb) :
    onImage hb i Z Y ((channels hb).rangeRestrict F) =
      (value F.val (axis b i) (outgoing b) Z Y,value F.val (axis b 0) (axis b 1) Z Y,
        value F.val (outgoing b) (incoming b) Z Y) :=
  rows_eq hb i Z Y (F := preimage hb ((channels hb).rangeRestrict F)) (G := F)
    (image_preimage hb _)

end Curvature.Optical.GoodRows
