import Curvature.Optical.Planar.Energy
import Curvature.Optical.CutTrace.Basic

/-!
# Positive regularity of a smooth section on almost every leaf

The intrinsic first-order domain is the closure of the gradient graph
with area measure. Use that graph before reading the smooth section
as a Euclidean list. Both density changes cost only a square root.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab RealEnergy)
open Sharp.Frame (Leaf ListSpace SlabField Word Smooth Regular spatialGradient orderOne
  orderOne_nonneg)
open Sobolev (L2Class axis Hs classicalGradient)
open Planar (Base Geometry strip)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K s t η : ℝ} {p q : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

theorem area_finite (L : Leaf K) (U : X → Tensor X p q)
    (hu : eLpNorm (L.list U) 2 volume < ⊤) :
    L.size U < ⊤ ∧ (L.size U).toReal ≤ √K * (eLpNorm (L.list U) 2 volume).toReal := by
  rw [L.size_list]
  have h := (Sharp.Frame.leaf_two L.P (L.list U)).1
  have hf := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := √K)) hu
  refine ⟨h.trans_lt hf,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg K)] using
    (ENNReal.toReal_mono hf.ne h)

private theorem combine {x y a b u v A B : ℝ} (hA : 0 ≤ A)
    (h : x ≤ A * y) (hy : y ^ 2 = a ^ 2 + b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ B * u) (hv : b ≤ B * v) : x ≤ A * B * (u + v) := by
  have he : y ≤ a + b := by nlinarith [mul_nonneg ha hb]
  rw [mul_assoc,mul_add B]
  exact h.trans (mul_le_mul_of_nonneg_left (he.trans (add_le_add hu hv)) hA)

theorem read_first (L : Leaf K) {U : X → Tensor X p q} (hs : Regular U)
    (hu : eLpNorm (L.list U) 2 volume < ⊤)
    (hv : eLpNorm (L.list (spatialGradient L.P U)) 2 volume < ⊤) :
    ∃ a : Hs.realSpace 1 2 (ListSpace (p+q)),
      ⇑(Hs.realPhysical zero_le_one a) =ᵐ[volume] L.list U ∧
      ‖a‖ ≤ (orderOne K (p+q) * √K) *
        ((eLpNorm (L.list U) 2 volume).toReal +
          (eLpNorm (L.list (spatialGradient L.P U)) 2 volume).toReal) := by
  obtain ⟨hu₁,hu₂⟩ := area_finite L _ hu
  obtain ⟨hv₁,hv₂⟩ := area_finite L _ hv
  obtain ⟨w,hw,_,hn⟩ := L.smooth_tensor hs hu₁ hv₁
  refine ⟨L.read₁ _ w,?_,?_⟩
  · rw [L.read₁_apply]
    exact (L.read_ae _ _).trans (L.P.ae_iff.mp hw)
  · exact combine (orderOne_nonneg K (p+q)) (L.read₁_bound _ w) hn
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hu₂ hv₂

variable (A : Geometry K s)

def spatial (F : SlabField p q) : SlabField p (q+1) :=
  fun z => spatialGradient (A.P z.1) (fun y => F (z.1,y)) z.2

def sliceNorm (F : SlabField p q) (t : ℝ) :=
  (eLpNorm (fun x => A.entries F (t,x)) 2 volume).toReal

def control (F : SlabField p q) (t : ℝ) :=
  orderOne K (p+q) * √K * (sliceNorm A F t + sliceNorm A (spatial A F) t)

theorem control_nonneg (F : SlabField p q) (t : ℝ) : 0 ≤ control A F t :=
  mul_nonneg (mul_nonneg (orderOne_nonneg _ _) (Real.sqrt_nonneg _))
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem leaf_first {F : SlabField p q} (hf : Smooth s F) (ht : t ∈ Icc 0 s)
    (hu : eLpNorm (fun x => A.entries F (t,x)) 2 volume < ⊤)
    (hv : eLpNorm (fun x => A.entries (spatial A F) (t,x)) 2 volume < ⊤) :
    ∃ a : Hs.realSpace 1 2 (ListSpace (p+q)),
      ⇑(Hs.realPhysical zero_le_one a) =ᵐ[volume] (fun x => A.entries F (t,x)) ∧
      ‖a‖ ≤ control A F t :=
  read_first (A.leaf t ht) (hf.slice ht) hu hv

end Curvature.Optical.CutTrace
