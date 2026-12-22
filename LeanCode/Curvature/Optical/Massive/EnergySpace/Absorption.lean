import Curvature.Optical.Massive.EnergySpace.Shift

/-!
# Absorbing the component correction

For `st:fm110-2:energy-space`, first work when the flat
gradient is square integrable. The reverse bound has no
dependence on the radius of a later spatial exhaustion.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Shift

open Sharp (X time slab openSlab)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)

variable {s M : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Shift s M V)
    {v : Base → V} {g w : Base → Gradient 2 V}

private theorem young {a b c : ℝ≥0∞} (ha : a < ⊤) (hb : b < ⊤) (hc : c < ⊤)
    (h : a^2 ≤ b*c) : 2*a ≤ b+c := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top hb hc).ne h
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul] at hh
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add hb.ne hc.ne,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hh,sq_nonneg (b.toReal-c.toReal)]

theorem shift_bound (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    2 * eLpNorm (A.apply v) 2 (slab s) ≤
      factor M * eLpNorm v 2 (slab s) + eLpNorm g 2 (slab s) := by
  apply young (A.mem hv hg).2 (ENNReal.mul_lt_top (factor_lt M) hv.2) hg.mem.2
  rw [mul_assoc]
  exact A.bound hv hg

theorem reverse (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (hg : SliceGradient s v (w + A.apply v)) :
    eLpNorm (w + A.apply v) 2 (slab s) ≤
      2 * eLpNorm w 2 (slab s) + factor M * eLpNorm v 2 (slab s) := by
  apply ENNReal.le_of_add_le_add_left hg.mem.2.ne
  rw [← two_mul]
  refine (mul_le_mul_right (eLpNorm_add_le hw.1 (A.measurable hv.1)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)) 2).trans ?_
  rw [mul_add]
  exact (add_le_add le_rfl (A.shift_bound hv hg)).trans_eq (by ac_rfl)

def covariant (v : Base → V) (g : Base → Gradient 2 V) := g - A.apply v

theorem forward (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    MemLp (A.covariant v g) 2 (slab s) ∧ A.Weak v (A.covariant v g) ∧
      eLpNorm (A.covariant v g) 2 (slab s) ≤
        2 * eLpNorm g 2 (slab s) + factor M * eLpNorm v 2 (slab s) := by
  refine ⟨hg.mem.sub (A.mem hv hg),?_,?_⟩
  · intro i
    simp only [covariant,Pi.sub_apply,sub_add_cancel]
    exact (slice_iff hv hg.mem).mp hg i
  have hh := (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (A.shift_bound hv hg)
  exact (eLpNorm_sub_le hg.mem.1 (A.measurable hv.1) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((add_le_add le_rfl hh).trans_eq (by rw [two_mul]; ac_rfl))

end Curvature.Optical.Massive.EnergySpace.Shift
