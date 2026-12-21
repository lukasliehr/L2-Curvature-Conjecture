import Curvature.ScalarRegion.CutData
import Curvature.ScalarRegion.ClosedCuts.Germs

/-!
# Scalar stress in a unit frame

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). For a covector D,
the tangential square at observer X is its ambient contraction plus
(D X)². This expression is continuous without choosing a frame field
on the graph.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

def tangentSq (g : Chart.Form ChartPoint) (X : ChartPoint) (D : row) :=
  D (g.inverse D) + D X ^ 2

def stress (g : Chart.Form ChartPoint) (D : row) (X : ChartPoint) : row :=
  D X • D - (D (g.inverse D) / 2) • g X

theorem stress_eval (g : Chart.Form ChartPoint) (D : row) (X Y : ChartPoint) :
    stress g D X Y = D X * D Y - D (g.inverse D) / 2 * g X Y := rfl

theorem tangent_sum {g : Chart.Form ChartPoint} (hi : g.IsInvertible)
    (D : row) {e : Basis Slot ℝ ChartPoint} (he : Observer.LorentzFrame g.toBilinForm e 0) :
    tangentSq g (e 0) D = ∑ i : Spatial, D (e i.succ)^2 := by
  let U := g.inverse D
  have hU : g U = D := hi.self_apply_inverse _
  have h := he.ortho.squared U
  rw [Fin.sum_univ_succ] at h
  simp only [← he.ortho.coord,Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,
    hU] at h
  have h₀ : g (e 0) (e 0) = -1 := by simpa using he 0 0
  have h₁ (i : Spatial) : g (e i.succ) (e 0) = 0 := by simpa using he i.succ 0
  simp only [h₀,h₁,mul_zero,add_zero] at h
  change D U + D (e 0) ^ 2 = _
  linarith only [h]

private theorem arithmetic {a b d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hc : (b - q*a)^2 ≤ d*q^2) :
    0 ≤ a*b - (d-a^2)/2 * (-q) ∧
      a*b - (d-a^2)/2 * (-q) ≤ q * (a^2+d) := by
  let r := q * (a^2 + d) / 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hx : (a*(b-q*a))^2 ≤ r^2 := by
    calc
      _ = a^2 * (b-q*a)^2 := mul_pow _ _ _
      _ ≤ a^2 * (d*q^2) := mul_le_mul_of_nonneg_left hc (sq_nonneg a)
      _ ≤ r^2 := by
        unfold r
        linarith only [sq_nonneg (q * (a^2-d))]
  have hh := abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs]) hr : |a*(b-q*a)| ≤ r)
  unfold r at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem stress_bounds {g : Chart.Form ChartPoint} {X Y : ChartPoint}
    (hi : g.IsInvertible) (hs : ∀ u v, g u v = g v u)
    {e : Basis Slot ℝ ChartPoint} (he : Observer.LorentzFrame g.toBilinForm e 0)
    (hu : g X X = -1) (hy : g Y Y ≤ 0) (hf : g Y X < 0) (D : row) :
    0 ≤ stress g D X Y ∧
      stress g D X Y ≤ -g Y X * (D X ^ 2 + tangentSq g X D) := by
  let q := -g Y X
  let U := g.inverse D + D X • X
  let W := Y - q • X
  have hD : g (g.inverse D) = D := hi.self_apply_inverse _
  have hU : g U X = 0 := by
    simp [U,hD,hu]
  have hW : g W X = 0 := by
    simp [W,q,hu]
  have hd : g U U = tangentSq g X D := by
    unfold tangentSq
    conv_lhs => rhs; rw [show U = g.inverse D + D X • X from rfl]
    rw [map_add,map_smul,hU,smul_zero,add_zero,hs,hD]
    simp [U,sq]
  have hw : g W W ≤ q^2 := by
    conv_lhs => rhs; rw [show W = Y - q • X from rfl]
    rw [map_sub,map_smul,hW,smul_zero,sub_zero,hs]
    unfold W q
    rw [map_sub,map_smul,smul_eq_mul]
    linarith only [hy]
  have hu' : g U W = D Y - q * D X := by
    conv_lhs => lhs; rw [show U = g.inverse D + D X • X from rfl]
    rw [map_add,map_smul,add_apply,smul_apply,hs X W,hW,smul_zero,add_zero,hD]
    simp [W]
  obtain ⟨b,hb,hb'⟩ := he.adapt hs hu
  have hc := hb'.ortho.cauchy U W
  simp only [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,hb,hU,hW,
    mul_zero,add_zero,hd,hu'] at hc
  have hn : 0 ≤ tangentSq g X D := by
    rw [← hb,tangent_sum hi D hb']
    positivity
  have ha := arithmetic hn (show 0 ≤ q from neg_nonneg.mpr hf.le)
    (hc.trans (mul_le_mul_of_nonneg_left hw hn))
  rw [stress_eval,hs X Y]
  have hq : -q = g Y X := neg_neg _
  have hh : tangentSq g X D - D X ^ 2 = D (g.inverse D) := add_sub_cancel_right _ _
  rw [hq,hh] at ha
  exact ha

end Curvature.ScalarRegion
