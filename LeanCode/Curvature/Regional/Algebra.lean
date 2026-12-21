import Curvature.Regional.Algebra.Insertion
import Curvature.Regional.Algebra.Pressure
import Curvature.Registration.ReferenceSlab

/-!
# Pointwise regional Bel–Robinson estimates

Part 18, Lemma 120.12 (`st:fd181-1:regional-algebra`). Work in
the original tangent space, including on either cap. The prescribed
frame fixes the orientation. The first-slot norm is used throughout.
-/

open Module
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.Regional

open Bel DivCurl Registration
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} (R : UnitSlab terminal) {m : ℕ}

abbrev Field (R : UnitSlab terminal) (m : ℕ) := Cap.Ambient A R.M 0 m

def length (W : Field R m) (p : R.M) :=
  R.C.metric.observerNorm (normal_unit (R.C.timelike p)) (W p)

def inserted (W : Field R (m+1)) (L : ∀ p : R.M, TangentSpace A p) : Field R m :=
  fun p => Tensor.insert 0 (L p) (W p)

def Weyl (p : R.M) (F : Tensor (TangentSpace A p) 0 4) :=
  letI := tangent_finite A p
  IsWeyl (R.C.metric.flat p) F

def q (W : Field R 4) (p : R.M) : Components :=
  letI := tangent_finite A p
  entries (R.C.frame p) (Q (R.C.metric.flat p) (R.C.frame p).orientation (W p))

def block (W : Field R 4) (p : R.M) : Block := pressure (q R W p)

theorem frame (p : R.M) :
    TFrame R.C.orientation (R.C.frame p).orientation (R.T p) (R.C.frame p) :=
  ⟨⟨normal_future_oriented R.C.orientation R.C.timelike R.C.past p,normal_unit (R.C.timelike p)⟩,
    R.C.first p,R.C.orthonormal p,rfl⟩

theorem length_nonneg (W : Field R m) (p : R.M) : 0 ≤ length R W p := Real.sqrt_nonneg _

theorem symmetric_bound (W : Field R 4) (p : R.M) (hw : Weyl R p (W p)) :
    (block R W p).IsSymm ∧ blockNorm (block R W p) ≤ pressureConstant * length R W p ^ 2 := by
  letI := tangent_finite A p
  let b := R.C.frame p
  have hb : Observer.LorentzFrame (R.C.metric.flat p).toLinearMap b 0 := R.C.orthonormal p
  have h : IsWeyl (R.C.metric.flat p) (W p) := hw
  have hi := Q_pairs_frame h hb b.orientation
  have he := (Q_components h hb rfl).2.2
  obtain ⟨hs,hu⟩ := pressure_bound hi (fun i j => (he i j).1)
  refine ⟨hs,hu.trans_eq ?_⟩
  have hd := ((frame R p).energy_density R.C.metric h).2
  unfold b
  rw [hd]
  unfold pressureConstant length
  ring

theorem regional_algebra (W : Field R 4) (p : R.M) (hw : Weyl R p (W p))
    (N : TangentSpace A p) (hn : R.g p N N = 1) (ho : R.g p (R.T p) N = 0) :
    let C := NullCancellation.transverse (q R W p) (spatialCoords (R.C.frame p) N)
    let L := R.T p + N
    (block R W p).IsSymm ∧ blockNorm (block R W p) ≤ pressureConstant * length R W p ^ 2 ∧
      blockNorm C ≤ 4 * √5 * length R W p *
        R.C.metric.observerNorm (normal_unit (R.C.timelike p)) (Tensor.insert 0 L (W p)) := by
  letI := tangent_finite A p
  obtain ⟨hs,hu⟩ := symmetric_bound R W p hw
  have hc := ((frame R p).null_cancellation R.C.metric (F := W p) hw hn ho).2
  rw [insertion_eq (frame R p) R.C.metric (F := W p) hw] at hc
  exact ⟨hs,hu,hc⟩

end Curvature.Regional
