import Curvature.Analysis.CalderonZygmund.Setting.Multiplier
import Curvature.Elliptic.CZBackground.Measure

/-!
# Signs on closed half-spaces and the constants for interpolation

Lemma 11.19 (`st:cz-a:interpolation`). The zero frequency has sign
one, also for the zero vector. The exponent in the second term is
the first power of two strictly larger than the requested exponent.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology SchwartzMap Real RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.CZ

def sign (v ξ : X) : ℂ := if ⟪v,ξ⟫ < 0 then -1 else 1

theorem measurable_sign : Measurable (fun z : X × X => sign z.1 z.2) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const

theorem norm_sign (v ξ : X) : ‖sign v ξ‖ = 1 := by unfold sign; split <;> simp

def signSymbol (v : X) : Symbol where
  val := sign v
  measurable := measurable_sign.comp (measurable_const.prodMk measurable_id)
  bound := 1
  le ξ := (norm_sign v ξ).le

theorem sign_isometry (v : X) (f : L2) : ‖(signSymbol v).op f‖ = ‖f‖ :=
  (signSymbol v).norm_eq (.of_forall (norm_sign v)) f

theorem sign_symmetric (v : X) (f g : L2) :
    Sobolev.pairing ℂ ((signSymbol v).op f) g = Sobolev.pairing ℂ f ((signSymbol v).op g) := by
  refine (signSymbol v).symmetric (fun ξ => ?_) f g
  change star (sign v ξ) = sign v ξ
  unfold sign; split <;> simp

theorem exists_index (p : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ p < 2 ^ n := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt p (by norm_num : (1:ℝ) < 2)
  exact ⟨k+1,by omega,hk.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩

def dyadicIndex (p : ℝ) := Nat.find (exists_index p)

theorem index_spec (p : ℝ) :
    1 ≤ dyadicIndex p ∧ p < 2 ^ dyadicIndex p :=
  Nat.find_spec (exists_index p)

theorem index_min {p : ℝ} {n : ℕ} (hn : 1 ≤ n) (hp : p < 2 ^ n) : dyadicIndex p ≤ n :=
  Nat.find_min' (exists_index p) ⟨hn,hp⟩

def interpolationConstant (p q A : ℝ) : ℝ :=
  (4 * p / (p - 2) + p * (2 * A) ^ q / (q - p)) ^ (1 / p)

def upperB (p : ℝ) : ℝ :=
  max 1 (interpolationConstant p (2 ^ dyadicIndex p) (3 ^ (dyadicIndex p - 1)))

def b (p : ℝ) : ℝ := if p = 2 then 1 else if 2 < p then upperB p else upperB (p / (p - 1))

theorem one_le_b (p : ℝ) : 1 ≤ b p := by
  unfold b upperB
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

theorem b_two : b 2 = 1 := if_pos rfl

theorem b_high {p : ℝ} (hp : 2 < p) : b p = upperB p :=
  (if_neg hp.ne').trans (if_pos hp)

theorem dual_gt {p : ℝ} (hp : 1 < p) (hl : p < 2) : 2 < p / (p-1) :=
  (lt_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)

theorem b_dual {p : ℝ} (hp : 1 < p) (hl : p < 2) : b p = b (p / (p-1)) := by
  rw [b_high (dual_gt hp hl),b,if_neg hl.ne,if_neg hl.not_gt]

end Curvature.Elliptic.CZ
