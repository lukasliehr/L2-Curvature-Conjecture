import Curvature.Optical.CutTrace.Positive.Gradient
import Curvature.Sharp.Euclidean

/-!
# Real components at nonnegative Sobolev orders

A single real coordinate is a contraction for the Fourier norm.
Use the exact square-sum identity also when applied to a representative
of unknown Sobolev regularity. At order one half the representative
is the given continuous time path at every time.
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

open Sharp.Euclidean (realSize realSize_physical)
open Sobolev (embedL2)
open scoped FourierTransform

variable {a b : ℝ} {r : ℕ}

theorem scalar_size (u : L2Class 2 (ListSpace r)) (i : Word r) :
    let P : ListSpace r →L[ℝ] ℝ := EuclideanSpace.proj i
    realSize a (P.compLp u) ≤ realSize a u := by
  intro P
  let v := P.compLp u
  let B := OrthonormalBasis.singleton Unit ℝ
  let C := EuclideanSpace.basisFun (Word r) ℝ
  have he : Sharp.Euclidean.component B () v = Sharp.Euclidean.component C i u := by
    apply Lp.ext
    have hc : ⇑v =ᵐ[volume] fun x => u x i := P.coeFn_compLp u
    filter_upwards [Sharp.Euclidean.component_ae B () v,Sharp.Euclidean.list_component u i,hc]
      with x hb hd hx
    simpa only [B,C,OrthonormalBasis.singleton_repr,hx] using hb.trans
      (show (B.repr (v x) () : ℂ) = Sharp.Euclidean.component C i u x by
        simpa [B,C,hx] using hd.symm)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  change realSize a v ^ (2:ℝ) ≤ _
  rw [ENNReal.rpow_two,ENNReal.rpow_two,Sharp.Euclidean.realSize_sq B,
    Fintype.sum_unique,he,Sharp.Euclidean.realSize_sq C]
  exact Finset.single_le_sum (f := fun j =>
    Sharp.hSize a (𝓕 (Sharp.Euclidean.component C j u) : L2Class 2 ℂ) ^ 2)
    (fun _ _ => bot_le) (Finset.mem_univ i)

theorem scalar_positive (ha : 0 ≤ a) {f : X → ListSpace r}
    (u : Hs.realSpace a 2 (ListSpace r)) (hu : ‖u‖ ≤ b)
    (he : ⇑(Hs.realPhysical ha u) =ᵐ[volume] f) (i : Word r) :
    Positive a (fun x => f x i) b := by
  let P : ListSpace r →L[ℝ] ℝ := EuclideanSpace.proj i
  let v := P.compLp (Hs.realPhysical ha u)
  have hc : realSize a v ≤ ‖u‖ₑ :=
    (scalar_size (a := a) (Hs.realPhysical ha u) i).trans_eq (realSize_physical ha u)
  have hm : v ∈ Set.range (Hs.realPhysical ha) := by
    rw [Sharp.Interpolation.mem_real_iff,Hs.mem_range_physical_iff]
    exact ⟨Sobolev.weighted_measurable a (Lp.aestronglyMeasurable _),hc.trans_lt enorm_lt_top⟩
  obtain ⟨w,hw⟩ := hm
  refine ⟨ha,w,?_,?_⟩
  · rw [← hw,realSize_physical,← ofReal_norm,← ofReal_norm] at hc
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hc |>.trans hu
  · rw [hw]
    have hv : ⇑v =ᵐ[volume] fun x => P (Hs.realPhysical ha u x) := P.coeFn_compLp _
    exact hv.trans (he.fun_comp P)

theorem half_list (u : RealEnergy s (ListSpace r)) (ht : t ∈ Icc 0 s) :
    ∃ a : Hs.realSpace (1/2) 2 (ListSpace r),
      Hs.realPhysical (by norm_num) a = u.value t ∧ ‖a‖ ≤ 35 * u.complex.E := by
  let C := Heat.Bands.Cutoff.standard
  have h := (u.complex.halfPath_physical C ht).trans (u.embed_value ht).symm
  let a : Hs.realSpace (1/2) 2 (ListSpace r) :=
    ⟨_,RealEnergy.real_of_physical (by norm_num) h⟩
  refine ⟨a,?_,u.complex.halfPath_norm C ht⟩
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical]
  exact h

end Curvature.Optical.CutTrace
