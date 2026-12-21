import Curvature.Heat.Bands.Powers
import Curvature.Interpolation.Norm
import Curvature.Interpolation.Constant

/-!
# Exact half-norm estimates for a band and its companion

The same proof applies to the complex calculus and the calculus on
the fixed real subspaces. The only norm identity used is the exact
one for the fourth root of the resolvent.
-/

open Filter Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Heat.Bands
open ClosedForm (quarterSymbol)
open Interpolation (Pair c c_pos)

variable {𝕜 H V : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (C : Cutoff) (op : Symbol →ₐ[ℝ] (H →L[𝕜] H))
    (P : Pair 𝕜 H H V)

/-- Both inequalities in `sc:heat:exact-band-interface` with the
original quadratic interpolation norm. -/
structure HalfBounds : Prop where
  mem : ∀ j x, C.project op j x ∈ P.finite (1/2)
  project : ∀ j x, P.seminorm (1/2) ⟨C.project op j x,mem j x⟩ ≤
    √(c (1/2)) * (2:ℝ) ^ (5/4:ℝ) * (2:ℝ) ^ ((j:ℝ)/2) * ‖C.project op j x‖
  enlarge : ∀ j (x : P.finite (1/2)), ‖C.enlarge op j x.val‖ ≤
    2 * c (1/2) ^ (-(1/2:ℝ)) * (2:ℝ) ^ (-((j:ℝ)/2)) * P.seminorm (1/2) x

theorem Cutoff.restore (j : ℕ) (x : H) :
    op quarterSymbol (op (C.amplified j) (C.project op j x)) = C.project op j x := by
  change (op quarterSymbol * op (C.amplified j) * C.project op j) x = _
  rw [← map_mul,C.quarter_amplified]
  exact DFunLike.congr_fun (C.enlarge_project op j) x

theorem Cutoff.exact_bands (hn : ∀ g, ‖op g‖ ≤ ‖g‖)
    (hm : ∀ x, x ∈ P.finite (1/2) ↔ x ∈ (op quarterSymbol).range)
    (hq : ∀ x, ∀ hx : op quarterSymbol x ∈ P.finite (1/2),
      P.seminorm (1/2) ⟨op quarterSymbol x,hx⟩ ^ 2 = c (1/2) * ‖x‖ ^ 2) :
    HalfBounds C op P := by
  have hc : 0 < c (1/2) := c_pos (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
  have he (x : H) (hx : x ∈ P.finite (1/2)) (y : H) (hy : op quarterSymbol y = x) :
      P.seminorm (1/2) ⟨x,hx⟩ = √(c (1/2)) * ‖y‖ := by
    subst x
    apply (sq_eq_sq₀ (show 0 ≤ P.seminorm (1/2) _ from ENNReal.toReal_nonneg)
      (by positivity)).mp
    rw [hq,mul_pow,Real.sq_sqrt hc.le]
  have hmem (j : ℕ) (x : H) : C.project op j x ∈ P.finite (1/2) :=
    (hm _).mpr ⟨_,C.restore op j x⟩
  refine ⟨hmem,?_,?_⟩
  · intro j x
    rw [he _ _ _ (C.restore op j x)]
    have hb := (op (C.amplified j)).le_of_opNorm_le
      ((hn _).trans (C.norm_amplified j)) (C.project op j x)
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq ?_
    unfold upper
    ring
  · rintro j ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (hm x).mp hx
    change op quarterSymbol y = x at hy
    rw [he x hx y hy]
    subst x
    change ‖(op (C.wide j) * op quarterSymbol) y‖ ≤ _
    rw [← map_mul]
    refine ((op _).le_of_opNorm_le ((hn _).trans (C.norm_damped j)) y).trans_eq ?_
    rw [Real.rpow_neg hc.le,← Real.sqrt_eq_rpow]
    have hp := Real.sqrt_pos.mpr hc
    unfold lower
    field_simp

end Curvature.Heat.Bands
