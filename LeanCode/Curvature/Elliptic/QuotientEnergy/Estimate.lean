import Curvature.Elliptic.QuotientEnergy.Identity

/-!
# Sharp estimate from testing by the weak partial

The coercive lower bound and all three source terms are evaluated
with the Euclidean vector L² norm. The zero-gradient case is included
before cancellation of the last norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {k : Index} {U V G F : Field Point} {r : Field ℝ}

def n₂ {E : Type*} [NormedAddCommGroup E] (f : Field E) : ℝ := (eLpNorm f 2 volume).toReal

theorem n₂_nonneg {E : Type*} [NormedAddCommGroup E] (f : Field E) : 0 ≤ n₂ f :=
  ENNReal.toReal_nonneg

theorem cauchy (hu : MemLp U 2 volume) (hv : MemLp V 2 volume) :
    |∫ x, ⟪U x,V x⟫| ≤ n₂ U * n₂ V := by
  rw [pair_class hu hv]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Lp.norm_toLp, Lp.norm_toLp]; rfl)

theorem n₂_action (h : Ellipticity q a b M) (hg : MemLp G 2 volume) (k : Index) :
    n₂ (act (coord k q) G) ≤ M * n₂ G := by
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := act (coord k q) G)
    (g := G) (c := M) ((h.partial_bound k).mono fun x hx =>
      (euclideanOperator _).le_of_opNorm_le hx (G x)) 2
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h.nonneg] at h'
  exact h'

theorem n₂_along (k : Index) (r : Field ℝ) : n₂ (along k r) = n₂ r := by
  unfold n₂
  rw [eLpNorm_congr_norm_ae (g := r) (.of_forall fun _ => by simp [along, norm_smul])]

theorem coercive (h : Ellipticity q a b M) (hd : MemLp U 2 volume) :
    a * n₂ U ^ 2 ≤ ∫ x, ⟪act q U x,U x⟫ := by
  have hself : n₂ U ^ 2 = ∫ x, ⟪U x,U x⟫ := by
    rw [pair_class hd hd, real_inner_self_eq_norm_sq, Lp.norm_toLp]
    rfl
  rw [hself, ← integral_const_mul]
  exact integral_mono_ae ((pair_integrable hd hd).const_mul a)
    (pair_integrable (mem_action h hd) hd)
    (.of_forall fun x => by dsimp only; rw [real_inner_self_eq_norm_sq]; exact (h.bounds x _).1)

theorem differentiated_estimate {u : Field ℝ} (h : Ellipticity q a b M)
    (hu : WeakGradient ⊤ u G) (hg : MemLp G 2 volume)
    (hr : MemLp r 2 volume) (he : Equation q G r F)
    {D J : Field Point} (hd : MemLp D 2 volume) (hj : MemLp J 2 volume)
    (hG : Partial ⊤ k G D) (hF : Partial ⊤ k F J) :
    n₂ D ≤ a⁻¹ * (n₂ r + n₂ J + M * n₂ G) := by
  obtain ⟨v, _, hv⟩ := test_as_energy hu hg hG hd
  have hq := mem_partial_action h hg k
  have ha := mem_action h hd
  have hb := mem_along k hr
  have hp := extend_test_identity ((ha.add (hj.add hq)).add hb)
    (differentiated_tests h hg hr he hd hj hG hF) v
  have hzero : (∫ x, ⟪(act q D + (J + act (coord k q) G) + along k r) x, D x⟫) = 0 := by
    refine Eq.trans ?_ hp
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  rw [pair_add (ha.add (hj.add hq)) hb hd, pair_add ha (hj.add hq) hd, pair_add hj hq hd] at hzero
  have h₁ := (abs_le.mp (cauchy hj hd)).1
  have h₂ := (abs_le.mp ((cauchy hq hd).trans
    (mul_le_mul_of_nonneg_right (n₂_action h hg k) (n₂_nonneg D)))).1
  have h₃ := (abs_le.mp (cauchy hb hd)).1
  rw [n₂_along] at h₃
  have hlow := coercive h hd
  have he' : (a * n₂ D) * n₂ D ≤ (n₂ r + n₂ J + M * n₂ G) * n₂ D := by
    linarith
  rw [le_inv_mul_iff₀ h.lower]
  rcases (n₂_nonneg D).eq_or_lt with hD|hD
  · rw [← hD, mul_zero]
    exact add_nonneg (add_nonneg (n₂_nonneg _) (n₂_nonneg _)) (mul_nonneg h.nonneg (n₂_nonneg _))
  exact le_of_mul_le_mul_right he' hD

end Curvature.Elliptic.QuotientEnergy
