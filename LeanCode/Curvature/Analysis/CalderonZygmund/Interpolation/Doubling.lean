import Curvature.Analysis.CalderonZygmund.Interpolation.Density
import Curvature.Analysis.CalderonZygmund.Interpolation.Square

/-!
# Doubling the exponent of the directional estimate

Lemma 11.19 (`st:cz-a:interpolation`). The smooth computation uses
one L² input for the product. Its finite Lʳ norm follows from the
Schwartz factor and the bounded split transform, before cancellation
of the L²ʳ norm. Approximation then handles the full class.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology SchwartzMap Real
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Interpolation

theorem square_norm (r : ℝ) (f : X → ℂ) :
    eLpNorm (fun x => f x ^ 2) (ENNReal.ofReal r) volume =
      eLpNorm f (ENNReal.ofReal (r*2)) volume ^ 2 := by
  rw [← eLpNorm_norm]
  simp_rw [norm_pow,← Real.rpow_two]
  rw [eLpNorm_norm_rpow f (by norm_num : (0:ℝ) < 2),ENNReal.rpow_two,
    ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 2)]

theorem quadratic {X Y Z A : ℝ≥0∞} (hy : Y < ⊤) (hz : Z < ⊤) (ha : 1 ≤ A)
    (hat : A < ⊤) (hx : X^2 ≤ 2*(A*Z) + Y^2) (hle : Z ≤ Y*X) : X ≤ 3*A*Y := by
  have ht : X ≠ ⊤ := by
    intro he
    rw [he] at hx
    have hu : 2*(A*Z) + Y^2 < ⊤ := by finiteness
    exact (by simpa using hx : ⊤ ≤ 2*(A*Z) + Y^2).not_gt hu
  rcases le_or_gt X Y with h|h
  · exact h.trans (le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le (by norm_num) ha))
  apply (ENNReal.mul_le_mul_iff_left (zero_le.trans_lt h).ne' ht).mp
  calc
    _ = X^2 := (sq _).symm
    _ ≤ _ := hx
    _ ≤ 2*(A*(Y*X)) + A*(Y*X) := add_le_add (by gcongr)
      ((pow_two Y).trans_le ((mul_le_mul_right h.le _).trans (le_mul_of_one_le_left' ha)))
    _ = _ := by ring

variable {r A : ℝ} {v : X}

theorem product_bound (hr : 0 < r) (f g : L2) :
    eLpNorm (fun x => f x * g x) (ENNReal.ofReal r) volume ≤
      eLpNorm f (ENNReal.ofReal (r*2)) volume * eLpNorm g (ENNReal.ofReal (r*2)) volume := by
  have h : Real.HolderTriple (r*2) (r*2) r := ⟨by field_simp; ring,by positivity,by positivity⟩
  haveI := h.ennrealOfReal
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := ENNReal.ofReal (r*2))
    (q := ENNReal.ofReal (r*2)) (r := ENNReal.ofReal r) (Lp.memLp f).1 (Lp.memLp g).1
    (fun z w => z*w) 1 ?_).trans_eq ?_
  · filter_upwards with x
    simp
  · simp

theorem doubled_smooth (hr : 1 ≤ r) (ha : 1 ≤ A) (h : Estimate (signSymbol v).op r A)
    (φ : 𝓢(X,ℂ)) :
    eLpNorm ((signSymbol v).op (φ.toLp 2)) (ENNReal.ofReal (r*2)) volume ≤
      ENNReal.ofReal (3*A) * eLpNorm φ (ENNReal.ofReal (r*2)) volume := by
  let T := (signSymbol v).op
  let f : L2 := φ.toLp 2
  obtain ⟨hs,g,hg,he⟩ := square_identity v φ
  change ⇑g =ᵐ[volume] (fun x => f x * T f x) at hg
  have hf (p) : MemLp f p volume := (φ.memLp p volume).ae_eq (φ.coeFn_toLp 2 volume).symm
  have hZ : MemLp g (ENNReal.ofReal r) volume :=
    (hs.mul' (r := ENNReal.ofReal r) (hf (ENNReal.ofReal r))).ae_eq hg.symm
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat,
    ← eLpNorm_congr_ae (φ.coeFn_toLp 2 volume)]
  refine quadratic (hf _).2 hZ.2 (ENNReal.one_le_ofReal.mpr ha) ENNReal.ofReal_lt_top ?_ ?_
  · rw [← square_norm,← square_norm]
    have h₀ : (fun x => T f x ^ 2) =ᵐ[volume]
        ((2:ℂ) • ⇑(T g) - (fun x => f x ^ 2)) := he
    rw [eLpNorm_congr_ae h₀]
    refine (eLpNorm_sub_le ((Lp.memLp (T g)).1.const_smul (2:ℂ)) ((Lp.memLp f).1.pow 2)
      (ENNReal.one_le_ofReal.mpr hr)).trans ?_
    rw [eLpNorm_const_smul,← ofReal_norm,Complex.norm_two,ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul_right (h g) _) le_rfl
  · rw [eLpNorm_congr_ae hg]
    exact product_bound (zero_lt_one.trans_le hr) f (T f)

theorem doubled (hr : 1 ≤ r) (ha : 1 ≤ A) (h : Estimate (signSymbol v).op r A) :
    Estimate (signSymbol v).op (r*2) (3*A) :=
  of_schwartz (by linarith) (by linarith) (doubled_smooth hr ha h)

theorem estimate_two (v : X) : Estimate (signSymbol v).op 2 1 := by
  intro f
  rw [ENNReal.ofReal_ofNat,ENNReal.ofReal_one,one_mul,← Lp.enorm_def,← Lp.enorm_def,
    ← ofReal_norm,← ofReal_norm,sign_isometry]

theorem dyadic (v : X) (n : ℕ) (hn : 1 ≤ n) :
    Estimate (signSymbol v).op (2^n) (3^(n-1)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using estimate_two v
  | succ n hn ih =>
    rw [pow_succ, Nat.succ_sub_one, show (3:ℝ)^n = 3*3^(n-1) by
      conv_lhs => rw [← Nat.sub_add_cancel hn,pow_succ,mul_comm]]
    exact doubled (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) ih

end Interpolation
end Curvature.Elliptic.CZ
