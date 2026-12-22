import Curvature.Optical.Massive.EnergySpace.Components
import Curvature.Optical.Massive.EnergySpace.Exhaustion
import Curvature.Optical.Massive.Sobolev

/-!
# Comparing the three bulk terms and the initial trace

For `st:fm110-2:energy-space`, isolate the norm arithmetic from
the two separate changes of metric and the comparison of the
interpolation norm on the constrained initial leaf.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Euclidean (SliceGradient)
open Sharp.PlaneSobolev (C C_pos half_range)
open Sobolev (L2Class Hs Gradient axis)

variable {s M : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Shift s M V)
    {v : Base → V} {w : Base → Gradient 2 V} (d : Components s v)

def multiplier (M : ℝ) := M ^ 2 * C (1/2) ^ 2

theorem factor_le (M : ℝ) : Shift.factor M ≤ ENNReal.ofReal (multiplier M) := by
  rw [Shift.factor,multiplier,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow
    (C_pos half_range).le]
  rcases le_total M 0 with h|h
  · rw [ENNReal.ofReal_of_nonpos h]
    simp
  rw [ENNReal.ofReal_pow h]

theorem bulk_transfer (hw : MemLp w 2 (slab s)) (h : A.Weak v w)
    {u : RealEnergy s V} (he : u.v =ᵐ[slab s] v) :
    eLpNorm u.dx 2 (slab s) ≤ 2 * eLpNorm w 2 (slab s) +
        Shift.factor M * eLpNorm v 2 (slab s) ∧
    eLpNorm w 2 (slab s) ≤ 2 * eLpNorm u.dx 2 (slab s) +
        Shift.factor M * eLpNorm v 2 (slab s) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hv := u.v_mem.ae_eq he
  have hg := A.recover hv hw h
  have heq := (u.sliceGradient.congr he EventuallyEq.rfl).unique hg
  rw [eLpNorm_congr_ae heq]
  refine ⟨A.recover_bound hv hw h,?_⟩
  have hh := (A.forward hv hg).2.2
  rwa [Shift.covariant,add_sub_cancel_right] at hh

def changeCost (M b : ℝ) := 10 + 2 * multiplier M + |b|

private theorem changeSize {a l x y f g : ℝ≥0∞} {M b : ℝ}
    (hxy : x ≤ 4*y + 2 * Shift.factor M * a)
    (hfg : f ≤ ENNReal.ofReal b * g) :
    l + x + a + f ≤ ENNReal.ofReal (changeCost M b) * (l + y + a + g) := by
  let z := l + y + a + g
  have hl : l ≤ z := le_self_add.trans (le_self_add.trans le_self_add)
  have hy : y ≤ z := le_add_self.trans (le_self_add.trans le_self_add)
  have ha : a ≤ z := le_add_self.trans le_self_add
  have hm : 0 ≤ multiplier M := by unfold multiplier; positivity
  have hb : (4:ℝ≥0∞) * y + 2 * Shift.factor M * a ≤
      4*z + 2 * ENNReal.ofReal (multiplier M) * z :=
    add_le_add (mul_le_mul_right hy _) (mul_le_mul' (mul_le_mul_right (factor_le _) _) ha)
  have hf := hfg.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self b))
    (show g ≤ z from le_add_self))
  refine (add_le_add (add_le_add (add_le_add hl (hxy.trans hb)) ha) hf).trans ?_
  rw [changeCost,ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  change z + (4*z + 2*ENNReal.ofReal (multiplier M)*z) + z + ENNReal.ofReal |b| * z ≤
    (10 + 2*ENNReal.ofReal (multiplier M) + ENNReal.ofReal |b|) * z
  calc
    _ = (6 + 2*ENNReal.ofReal (multiplier M) + ENNReal.ofReal |b|) * z := by ring
    _ ≤ _ := mul_le_mul_left (by gcongr; norm_num) _

theorem comparison {a l x y w f g : ℝ≥0∞} {M b : ℝ}
    (h₁ : x ≤ 2*w + Shift.factor M * a) (h₂ : w ≤ 2*x + Shift.factor M * a)
    (h₃ : w ≤ 2*y) (h₄ : y ≤ 2*w)
    (hfg : f ≤ ENNReal.ofReal b * g) (hgf : g ≤ ENNReal.ofReal b * f) :
    l + x + a + f ≤ ENNReal.ofReal (changeCost M b) * (l + y + a + g) ∧
    l + y + a + g ≤ ENNReal.ofReal (changeCost M b) * (l + x + a + f) := by
  constructor
  · apply changeSize _ hfg
    refine h₁.trans (add_le_add ?_ ?_)
    · exact (mul_le_mul_right h₃ 2).trans_eq (by ring)
    exact mul_le_mul_left (le_mul_of_one_le_left zero_le (by norm_num)) _
  apply changeSize _ hgf
  exact h₄.trans ((mul_le_mul_right h₂ 2).trans_eq (by ring))

end Curvature.Optical.Massive.EnergySpace
