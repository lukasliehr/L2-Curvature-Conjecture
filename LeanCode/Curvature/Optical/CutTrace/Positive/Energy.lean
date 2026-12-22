import Curvature.Optical.CutTrace.Positive.Gradient

/-!
# Comparing the real list energy with the geometric energy

All constants are chosen before the slab and before the tensor. The
half-order contribution comes from the actual weak time representative.
In particular the argument also applies when the size parameter is zero.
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

open Sharp.Frame (frameFactor frameFactor_pos)
open Sharp.Euclidean (realSize)

def readCost (K : ℝ) (r : ℕ) :=
  1 + orderOne K r * √K + frameFactor K r (1/2)

theorem readCost_pos (hK : 0 < K) (r : ℕ) : 0 < readCost K r :=
  add_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (orderOne_nonneg _ _) (Real.sqrt_nonneg _)))
    (frameFactor_pos hK r (by norm_num))

variable {A : Geometry K s} {F : SlabField p q}

theorem size_terms (u : A.Bulk F) :
    A.two u.dt ≤ u.size ∧ A.two F + A.two u.dx ≤ u.size ∧ u.traceSize ≤ u.size := by
  unfold Geometry.Bulk.size
  exact ⟨le_trans (le_trans le_self_add le_self_add) le_self_add,
    (add_comm _ _).trans_le ((add_le_add_left le_add_self _).trans le_self_add),le_add_self⟩

private theorem combine {x y z w d k h : ℝ≥0∞}
    (hx : x + z ≤ d) (hy : y ≤ k * d) (hw : w ≤ h * d) :
    x + y + z + w ≤ (1 + k + h) * d := by
  rw [add_mul,add_mul,one_mul,add_right_comm x y z]
  exact add_le_add (add_le_add hx hy) hw

theorem list_bound (hf : Smooth s F) (u : A.Bulk F) (a : RealEnergy s (ListSpace (p+q)))
    (hv : A.entries F =ᵐ[slab s] a.v) (ht : A.entries u.dt =ᵐ[slab s] a.dt)
    (hx : listGradient A F =ᵐ[slab s] a.dx) (he : EqOn a.value u.value (Icc 0 s)) :
    a.size ≤ ENNReal.ofReal (readCost K (p+q)) * u.size := by
  have hp := (A.P 0).pos
  have hc := mul_nonneg (orderOne_nonneg K (p+q)) (Real.sqrt_nonneg K)
  have he₀ := he (left_mem_Icc.mpr A.time.1.le)
  rw [RealEnergy.size,← eLpNorm_congr_ae ht,← eLpNorm_congr_ae hx,← eLpNorm_congr_ae hv,
    ← A.two_eq,← A.two_eq,he₀,readCost,ENNReal.ofReal_add (add_nonneg zero_le_one hc)
      (frameFactor_pos hp _ (by norm_num)).le,ENNReal.ofReal_add zero_le_one hc,ENNReal.ofReal_one]
  refine combine ?_ ?_ ?_
  · exact (add_le_add_left le_self_add _).trans le_self_add
  · exact (gradient_bound hf u).trans ((control_bound hf u).2.trans
      (mul_le_mul_right (size_terms u).2.1 _))
  · have hh := A.initialLeaf.fractional_read (p+q) (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num) u.trace
    rw [Geometry.Bulk.trace,ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh.trans (mul_le_mul_right (size_terms u).2.2 _)

theorem energy_control (hf : Smooth s F) (h : A.energy F ≤ ENNReal.ofReal (K*η)) (hη : 0 ≤ η) :
    ∃ (u : A.Bulk F) (a : RealEnergy s (ListSpace (p+q))),
      EqOn a.value u.value (Icc 0 s) ∧
      a.complex.E ≤ readCost K (p+q) * (K*η) ∧
      eLpNorm (control A F) 2 (time s) ≤ ENNReal.ofReal (readCost K (p+q) * (K*η)) := by
  have hp := (A.P 0).pos
  have hn : Nonempty (A.Bulk F) := by
    by_contra hn
    rw [A.energy_outside hn] at h
    exact ENNReal.ofReal_lt_top.not_ge h
  obtain ⟨u⟩ := hn
  rw [A.energy_of_bulk u] at h
  obtain ⟨a,hv,ht,hx,he⟩ := list_energy hf u
  have hb := (list_bound hf u a hv ht hx he).trans (mul_le_mul_right h _)
  have ha := (readCost_pos hp (p+q)).le
  rw [a.size_complex,← ENNReal.ofReal_mul ha,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ha (mul_nonneg hp.le hη))] at hb
  refine ⟨u,a,he,hb,?_⟩
  have hc : orderOne K (p+q) * √K ≤ readCost K (p+q) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (frameFactor_pos hp _ (by norm_num)).le)
  rw [ENNReal.ofReal_mul ha]
  exact (control_bound hf u).2.trans <| mul_le_mul' (ENNReal.ofReal_le_ofReal hc)
    ((size_terms u).2.1.trans h)

end Curvature.Optical.CutTrace
