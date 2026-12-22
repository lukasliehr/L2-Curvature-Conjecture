import Curvature.Optical.Planar.Weak.Classical
import Curvature.Optical.Planar.Parallel
import Curvature.Sobolev.ComplexTests

/-!
# Weak time derivative in a parallel frame

For (N3) of `st:planar:norms`, apply the smooth-factor product rule
to each coordinate of the weak field and each column of the reading
map. Its derivative on a fixed tensor is exactly the read connection
action on that tensor. Thus the two connection corrections cancel
before summation of the real component identities.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X openSlab slab)
open Sharp.Frame (basis Word ListSpace Smooth SlabField words)
open Sobolev (HasWeakDeriv)

variable {K T : ℝ} {p q : ℕ}

private theorem read_sum (L : Dual ℝ (Tensor X p q)) (F : Tensor X p q) :
    (∑ ij, L (Tensor.basis basis p q ij) • Tensor.components basis p q F ij) = L F := by
  have he := congrArg L ((Tensor.basis basis p q).sum_repr F)
  rw [map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun ij _ => ?_) he
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem WeakDirection.read {w : Base} {Γ : Base → Mat} {F G : SlabField p q}
    (h : WeakDirection volume (openSlab T) w Γ F G) (L : Base → Dual ℝ (Tensor X p q))
    (hL : ∀ U, ContDiffOn ℝ ∞ (fun z => L z U) (openSlab T))
    (hD : ∀ U z, z ∈ openSlab T →
      fderiv ℝ (fun y => L y U) z w = L z (action (Γ z) p q U)) :
    HasWeakDeriv volume (openSlab T) [w] (fun z => L z (F z)) (fun z => L z (G z)) := by
  let B := Tensor.basis basis p q
  have hp (ij : Tensor.Index (Fin 2) p q) := (h ij.1 ij.2).mul_cutoff (hL (B ij))
  have hs := HasWeakDeriv.finset_sum Finset.univ (fun ij _ => hp ij)
  refine hs.congr (Eventually.of_forall fun z => read_sum (L z) (F z)) ?_
  filter_upwards [ae_restrict_mem (openSlab T).isOpen.measurableSet] with z hz
  rw [Finset.sum_add_distrib,read_sum]
  have he : (∑ ij, fderiv ℝ (fun y => L y (B ij)) z w • Tensor.components basis p q
      (F z) (ij.1,ij.2)) = L z (action (Γ z) p q (F z)) := by
    simp only [hD _ _ hz]
    exact read_sum ((L z).comp (action (Γ z) p q)) (F z)
  rw [he,map_sub,sub_add_cancel]

theorem weak_list {r : ℕ} {u v : Base → ListSpace r}
    (hw : ∀ i, HasWeakDeriv volume (openSlab T) [(1,0)] (fun z => u z i) (fun z => v z i)) :
    HasWeakDeriv volume (openSlab T) [(1,0)] u v := by
  let b := EuclideanSpace.basisFun (Word r) ℝ
  let E (i : Word r) := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  have he := HasWeakDeriv.finset_sum Finset.univ (fun i _ => (hw i).postcomp (E i))
  exact he.congr (Eventually.of_forall fun z => b.sum_repr (u z))
    (Eventually.of_forall fun z => b.sum_repr (v z))

namespace Geometry

variable (A : Geometry K T) {F G : SlabField p q}

theorem weak_time_entry (h : WeakTime T A.B F G) (i : Word p) (j : Word q) :
    HasWeakDeriv volume (openSlab T) [(1,0)]
      (fun z => Tensor.components (A.e z.1 z.2) p q (F z) (i,j))
      (fun z => Tensor.components (A.e z.1 z.2) p q (G z) (i,j)) := by
  let L : Base → Dual ℝ (Tensor X p q) := fun z =>
    (LinearMap.proj (i,j)).comp (Tensor.components (A.e z.1 z.2) p q).toLinearMap
  have hc (U : Tensor X p q) : ContDiffOn ℝ ∞ (fun z => L z U) (openSlab T) :=
    (A.smooth_entry (Smooth.const U) i j).mono open_subset
  apply WeakDirection.read h L hc
  intro U z hz
  have ht := (open_subset hz).1
  have hd := ((hc U).differentiableOn (by simp)).differentiableAt ((openSlab T).isOpen.mem_nhds hz)
  have he : HasDerivWithinAt (fun t => L (t,z.2) U)
      (fderivWithin ℝ (fun y => L y U) (ClosedData.cylinder 0 T X) z (1,0)) (Icc 0 T) z.1 :=
    ClosedData.time_derivative (z := z) (f := fun y => L y U) hd.differentiableWithinAt
  have hh := A.entry_time (Smooth.const U) ht z.2 i j
  rw [← A.Dt_const U (open_subset hz)]
  rw [fderivWithin_of_mem_nhds (show ClosedData.cylinder 0 T X ∈ 𝓝 z from
    mem_of_superset ((openSlab T).isOpen.mem_nhds hz) open_subset)] at he
  exact (he.derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)).symm.trans
    (hh.derivWithin (uniqueDiffOn_Icc A.time.1 _ ht))

theorem weak_time_entries (h : WeakTime T A.B F G) :
    HasWeakDeriv volume (openSlab T) [(1,0)] (A.entries F) (A.entries G) :=
  weak_list fun w => A.weak_time_entry h ((words p q).symm w).1 ((words p q).symm w).2

end Geometry
end Curvature.Optical.Planar
