import Curvature.Registration.Prefix.Budgets.Smooth

/-!
# Registered coefficients and ordered words on the cylinder

The frame derivatives here agree with the spatial chart operators
including at the endpoints. All mixed norms use Borel restrictions
of the original smooth fields.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Curvature.Terminal
open Temporal (Model)
local notation "A" => 𝓡∂ 4

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {B : SignedReference s cStar Cext M η}
    (I : Base W F B) {z : Model}

theorem coord_word_congr {f g : Model → ℝ} (he : EqOn f g (I.G.capParameters I.size).K)
    (p : ℕ) (l : Word p) : EqOn (I.coord.word p l f) (I.coord.word p l g)
      (I.G.capParameters I.size).K := by
  induction p with
  | zero => exact he
  | succ p ih =>
    intro x hx
    have hh := ih (Fin.tail l)
    rw [SpatialCap.Cylinder.word,SpatialCap.Cylinder.word,SpatialCap.Cylinder.d,
      SpatialCap.Cylinder.along,fderivWithin_congr hh (hh hx)]
    rfl

theorem coord_word_A (p : ℕ) (l : Word p) (a i j : Slot)
    (hz : z ∈ (I.G.capParameters I.size).K) :
    I.coord.word p l (fun y => I.coord.A a y i j) z =
      Orders.ordered I.cap.R p I.cap.R.C.A (l,a) (I.cap.R.Y z) i j := by
  have he : EqOn (fun y => I.coord.A a y i j) (fun y => I.cap.R.C.A a (I.cap.R.Y y) i j)
      (I.G.capParameters I.size).K :=
    fun _ hy => congrArg (fun U : Mat => U i j) (Family.A_eq I.cap.B I.G I.size hy a)
  exact (I.coord_word_congr he p l hz).trans (I.coord_ordered I.cap.R.full_smooth a i j p l hz)

theorem coord_word_B (p : ℕ) (l : Word p) (a : Spatial) (i j : Slot)
    (hz : z ∈ (I.G.capParameters I.size).K) :
    I.coord.word p l (Orders.entry I.cap.R 0 Fin.elim0 a i j ∘ I.cap.R.Y) z =
      Orders.entry I.cap.R p l a i j (I.cap.R.Y z) :=
  I.coord_ordered I.cap.R.potential_smooth a i j p l hz

theorem coord_error (p : ℕ) (l : Word p) (a : Spatial) (i j : Slot)
    (hz : z ∈ (I.G.capParameters I.size).K) :
    Orders.error I.cap.R p (l,a) (I.cap.R.Y z) i j =
      I.coord.word p l (fun y => I.coord.A a.succ y i j) z -
        ∑ m, ∑ k, WeylArray.epsilon a m k *
          I.coord.d m (I.coord.word p l (Orders.entry I.cap.R 0 Fin.elim0 k i j ∘ I.cap.R.Y)) z := by
  rw [I.coord_word_A _ _ _ _ _ hz]
  simp only [Orders.error,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
    congrArg (WeylArray.epsilon a m k * ·) ?_)
  have he : EqOn (I.coord.word p l (Orders.entry I.cap.R 0 Fin.elim0 k i j ∘ I.cap.R.Y))
      (Orders.entry I.cap.R p l k i j ∘ I.cap.R.Y) (I.G.capParameters I.size).K :=
    fun _ h => I.coord_word_B p l k i j h
  rw [SpatialCap.Cylinder.d,SpatialCap.Cylinder.along,fderivWithin_congr he (he hz)]
  exact (I.coord_along (I.cap.R.potential_smooth.ordered p (l,k) i j) hz m.succ).symm

theorem Z_measurable :
    Measurable (fun t : SpatialCap.times => Lorentz.weak (I.localVolume t.val)
      (fun x => I.labelLength I.cap.R.Z (t.val,x)) 3) :=
  (I.cylinder_measurable _ I.cap.R.Z_smooth.cont (q := ⊤) le_top).2

theorem error_measurable {p : ℕ} (l : Word p) (β : Slot) :
    Measurable (fun t : SpatialCap.times => eLpNorm
      (fun x => I.labelLength (Prefix.errorDerivative I.cap.R l β) (t.val,x)) 3
        (I.localVolume t.val)) :=
  (I.cylinder_measurable _ (I.cap.R.errorDerivative_smooth l β).cont (q := 3) (by norm_num)).1

theorem ordered_measurable (p : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Measurable (fun t : SpatialCap.times => eLpNorm
      (fun x => I.labelLength (Orders.ordered I.cap.R p I.cap.R.C.A) (t.val,x)) q
        (I.localVolume t.val)) :=
  (I.cylinder_measurable _ (I.cap.R.full_smooth.ordered p).cont hq).1

theorem ordered_time_measurable (p : ℕ) :
    Measurable (fun t : SpatialCap.times => eLpNorm
      (fun x => I.labelLength (Orders.ordered I.cap.R p (I.cap.R.dt I.cap.R.C.spatialA))
        (t.val,x)) 6 (I.localVolume t.val)) :=
  (I.cylinder_measurable _ (I.cap.R.spatial_smooth.temporal.ordered p).cont
    (q := 6) (by norm_num)).1

end Family.Base
end Curvature.Registration
