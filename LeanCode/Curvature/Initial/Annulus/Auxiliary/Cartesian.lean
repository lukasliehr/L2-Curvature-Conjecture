import Curvature.Initial.Annulus.Auxiliary.Cartesian.Order
import Curvature.Weighted.Conventions

/-!
# Low Cartesian norm of the auxiliary pair

Lemma 46.3(4) (`st:initial-defects:aux`). The constant depends only
on the physical low constant, the order-three annular bound and
the volume of the fixed unit ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary

open Cartesian (volumeCost volumeCost_pos)
open Atoms.NormalizedWeights (scaleH scaleK)
open Weighted (JetIndex)
open Extension.Classical (X Sym eSym Choices Setup Matrix3 entries entries_e)
open Extension.Classical.Interior.Holder (asMatrix)

theorem cartesian (C L : ℝ) (hC : 1 ≤ C) (hL : 1 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p), p.W.C = C →
      annularNorm D.g D.k 3 ≤ ENNReal.ofReal (L * D.d.η.toReal) →
      cartesianNorm D.g D.k ≤ ENNReal.ofReal (K * D.d.η.toReal) := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  have hv := volumeCost_pos
  refine ⟨4*C + 14*L*volumeCost,by linarith [mul_nonneg hl hv],?_⟩
  intro c S p D he h
  have ha := mul_nonneg hl (ENNReal.toReal_nonneg (a := D.d.η))
  have hg := Cartesian.order (u := fun x => D.g x - 1)
    (v := fun x => scaleH D.w.g x - eSym)
    (D.smooth_metric.sub contDiff_const) (D.physical.smooth.1.sub contDiff_const)
    ha (by decide : 2 ≤ 3) (le_rfl : (-1/2:ℝ) ≤ -1/2)
    (by
      intro x hx
      dsimp only [Function.comp_apply]
      rw [(D.inner (le_of_lt hx)).1]
      change entries (D.w.g ((4:ℝ) • x)).val - 1 =
        entries ((D.w.g ((4:ℝ) • x)).val - Extension.Classical.e)
      rw [map_sub,entries_e])
    (fun x hx => sub_eq_zero.mpr (D.outer (le_of_lt hx)).1)
    (le_self_add.trans h)
  have hk := Cartesian.order (u := D.k) (v := scaleK 1 D.w.k)
    D.smooth_second D.physical.smooth.2 ha (by decide : 1 ≤ 3)
    (by norm_num : (-3/2:ℝ) ≤ -1/2)
    (fun x hx => (D.inner (le_of_lt hx)).2.trans (congrFun D.l_eq x))
    (fun x hx => (D.outer (le_of_lt hx)).2) (le_add_self.trans h)
  have h₂ : Fintype.card (JetIndex 2) = 10 := (Weighted.jetIndex_card _).trans (by decide)
  have h₁ : Fintype.card (JetIndex 1) = 4 := (Weighted.jetIndex_card _).trans (by decide)
  refine (add_le_add hg hk).trans ?_
  rw [h₂,h₁,Nat.cast_ofNat,Nat.cast_ofNat,add_add_add_comm,← mul_add]
  have hb := D.physical.low
  have hh : 2 * ENNReal.ofReal p.W.C * D.d.η = ENNReal.ofReal (2*C*D.d.η.toReal) := by
    rw [he,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_toReal D.d.finite.ne,
      ENNReal.ofReal_ofNat]
  rw [hh] at hb
  refine (add_le_add (mul_le_mul_right hb 2) le_rfl).trans ?_
  have ha' (r : ℝ) : 2 * ENNReal.ofReal r = ENNReal.ofReal (2*r) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  rw [ha',
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Curvature.Initial.Annulus.Auxiliary
