import Curvature.Harmonic.Exterior.Annulus.Bounds
import Curvature.Harmonic.Exterior.Annulus.Tail

/-!
# Joining the exterior estimate to the compact annulus

Proposition 17.68. Choose the numerical bound from the order,
the two radii and the common tail bound alone. The dependence on
the actual fields in the compact annulus is linear.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (Region vol exterior StringIndex directions)
open Sobolev (directional axis)
open Sobolev.Morrey (supSize)
open Extension.Ball.Density (D₁)
open LimitNotation (classicalArray cSize)
open Calculus.ProductDerivative (Field)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {x : X} {R T D : ℝ} {q j : ℕ}

open Weighted (MemSobolev)

theorem annular_bound (q : ℕ) {R T D : ℝ} (_hR : 0 < R) (hT : R ≤ T) (hd : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Region} {G J : Field}, {x : X | R ≤ ‖x‖} ⊆ Ω →
      ContDiffOn ℝ ∞ G Ω → ContDiffOn ℝ ∞ J Ω → Control G J q T D →
      MemSobolev (exterior R) q (D₁ G) ∧ MemSobolev (exterior R) q J ∧
      hnorm (exterior R) q (D₁ G) + hnorm (exterior R) q J ≤ ENNReal.ofReal B *
        (1 + cSize (annulus R T) (q+1) G + cSize (annulus R T) q J) := by
  obtain ⟨K,hK,ht⟩ := tail_bound q hd
  let B := K + (factor q R T).toReal
  have hb : 0 < B := hK.trans_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hc : ENNReal.ofReal K ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have ha : factor q R T ≤ ENNReal.ofReal B := by
    rw [ENNReal.le_ofReal_iff_toReal_le (factor_finite _ _ _).ne hb.le]
    exact le_add_of_nonneg_left hK.le
  refine ⟨B,hb,?_⟩
  intro Ω G J hsub hg hj h
  have hs : (exterior R : Set X) ⊆ Ω := fun _ hx => hsub (le_of_lt (show R < ‖_‖ from hx))
  have hs' : (exterior T : Set X) ⊆ Ω := fun _ hx => hsub (hT.trans (le_of_lt (show T < ‖_‖ from hx)))
  have hm : annulus R T ⊆ Ω := fun _ hx => hsub hx.1
  have he := (ht (hg.mono hs') (hj.mono hs') h).trans hc
  have hh : hnorm (exterior R) q (D₁ G) + hnorm (exterior R) q J ≤ ENNReal.ofReal B *
      (1 + cSize (annulus R T) (q+1) G + cSize (annulus R T) q J) := by
    refine (add_le_add (annulus_first hT hsub hg q) (annulus_sum hT hsub hj q)).trans ?_
    rw [add_add_add_comm,mul_add,mul_add,mul_one,add_assoc (ENNReal.ofReal B)]
    exact add_le_add he (add_le_add (mul_le_mul_left ha _) (mul_le_mul_left ha _))
  have hf := hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,annulus_cSize hg hm _⟩,
      annulus_cSize hj hm _⟩))
  exact ⟨memSobolev_of_hnorm ((first_smooth hg).mono hs) (ENNReal.add_lt_top.mp hf).1,
    memSobolev_of_hnorm (hj.mono hs) (ENNReal.add_lt_top.mp hf).2,hh⟩

end Curvature.Harmonic.ExteriorChart
