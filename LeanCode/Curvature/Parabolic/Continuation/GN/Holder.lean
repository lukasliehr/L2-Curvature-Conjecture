import Curvature.Parabolic.GraphSetting.Coordinates
import Curvature.Sequence.Holder

/-!
# Exponents for adjacent interpolation

For Lemma 21.2 (`sc:paracont:gn`), use the reciprocal exponent
throughout so that order zero works uniformly in the product bound.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Parabolic.Continuation.GN
open Graph (Plane)

def exponent (m i : ℕ) := (ENNReal.ofReal ((i:ℝ)/(2*m)))⁻¹

variable {m i : ℕ}

theorem exponent_zero (m : ℕ) : exponent m 0 = ⊤ := by simp [exponent]

theorem exponent_pos (hm : 1 ≤ m) (hi : 0 < i) :
    exponent m i = ENNReal.ofReal (2*(m:ℝ)/i) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [exponent,← ENNReal.ofReal_inv_of_pos (by positivity),inv_div]

theorem exponent_end (hm : 1 ≤ m) : exponent m m = 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [exponent_pos hm hm,mul_div_cancel_right₀ _ hm'.ne']
  norm_num

theorem exponent_reciprocal (hi : i+2 ≤ m) :
    let p := 2*(m:ℝ)/(i+1)
    (exponent m i)⁻¹ + (exponent m (i+2))⁻¹ +
      (ENNReal.ofReal p / ENNReal.ofReal (p-2))⁻¹ = (1:ℝ≥0∞)⁻¹ := by
  intro p
  have hi' : (i:ℝ)+2 ≤ m := by exact_mod_cast hi
  have hm : (0:ℝ) < m := by linarith
  have hp : 2 < p := (lt_div_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith)
  have hp' : 0 < p := by linarith
  rw [exponent,exponent,inv_inv,inv_inv,ENNReal.inv_div (.inl ENNReal.ofReal_ne_top)
    (.inr (ENNReal.ofReal_pos.mpr hp').ne'),← ENNReal.ofReal_div_of_pos hp',
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) hp'.le),inv_one,
    ← ENNReal.ofReal_one]
  congr 1
  unfold p
  push_cast
  field_simp
  ring

variable {u v w : Plane → ℝ} {a b : ℝ≥0∞} {p : ℝ}

/-- The two square-integrable factors suffice for all cutoff terms. -/
theorem integrable_product (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) {C : ℝ} (hb : ∀ x, w x ≤ C)
    (hp : 0 ≤ p) : Integrable (fun x => u x * v x * w x ^ p) volume := by
  have hi := (hu.integrable_mul hv).norm.mul_const (C ^ p)
  refine hi.mono' ((hu.1.mul hv.1).mul (hw.measurable.pow_const p).aestronglyMeasurable) ?_
  refine .of_forall fun x => ?_
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn x) (hb x) hp) (norm_nonneg _)

theorem mem_exponent (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) (hl : MemLp w 2 volume)
    {C : ℝ} (hb : ∀ x, w x ≤ C) (hm : 1 ≤ m) (hi : i ≤ m) :
    MemLp w (exponent m i) volume := by
  by_cases hz : i = 0
  · rw [hz,exponent_zero]
    exact memLp_top_of_bound hl.1 C (.of_forall fun x =>
      (Real.norm_of_nonneg (hn x)).le.trans (hb x))
  have hi' : 0 < (i:ℝ) := by positivity
  let p := 2*(m:ℝ)/i
  have hp : 2 ≤ p := (le_div_iff₀ hi').mpr
    (by linarith [show (i:ℝ) ≤ m by exact_mod_cast hi])
  have hp' : 0 < p := by linarith
  rw [exponent_pos hm (Nat.pos_of_ne_zero hz),← integrable_norm_rpow_iff hl.1
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp'.le]
  refine (integrable_product hl hl hw hn hb (sub_nonneg.mpr hp)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hn _),← sq,← Real.rpow_two,
    ← Real.rpow_add_of_nonneg (hn _) (by norm_num) (sub_nonneg.mpr hp),show 2 + (p-2) = p by ring]

theorem lpNorm_power (hw : MemLp w a volume) (hn : ∀ x, 0 ≤ w x) (hp : 0 < p) :
    MemLp (fun x => w x ^ p) (a / ENNReal.ofReal p) volume ∧
    lpNorm (fun x => w x ^ p) (a / ENNReal.ofReal p) volume = lpNorm w a volume ^ p := by
  have he : (fun x => w x ^ p) = fun x => ‖w x‖ ^ p := by
    funext x
    rw [Real.norm_of_nonneg (hn _)]
  have h := hw.norm_rpow_div (ENNReal.ofReal p)
  rw [ENNReal.toReal_ofReal hp.le] at h
  rw [he]
  refine ⟨h,?_⟩
  rw [← toReal_eLpNorm h.1,← toReal_eLpNorm hw.1,Sequence.power_norm _ hp,
    ENNReal.toReal_rpow]

theorem holder_three (hu : MemLp u a volume) (hv : MemLp v b volume)
    (hw : MemLp w (ENNReal.ofReal p) volume) (hn : ∀ x, 0 ≤ w x) (hp : 2 < p)
    (he : a⁻¹ + b⁻¹ + (ENNReal.ofReal p / ENNReal.ofReal (p-2))⁻¹ = (1:ℝ≥0∞)⁻¹) :
    (∫ x, u x * v x * w x ^ (p-2)) ≤
      lpNorm u a volume * lpNorm v b volume * lpNorm w (ENNReal.ofReal p) volume ^ (p-2) := by
  obtain ⟨hw',he'⟩ := lpNorm_power hw hn (sub_pos.mpr hp)
  let f : Fin 3 → Plane → ℝ := ![u,v,fun x => w x ^ (p-2)]
  let q : Fin 3 → ℝ≥0∞ := ![a,b,ENNReal.ofReal p / ENNReal.ofReal (p-2)]
  have hs : ∑ i, (q i)⁻¹ = (1:ℝ≥0∞)⁻¹ := by simpa [q,Fin.sum_univ_three] using he
  have hf (i : Fin 3) (_ : i ∈ Finset.univ) : MemLp (f i) (q i) volume := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw'
  obtain ⟨h,hb⟩ := holder_finset_prod Finset.univ_nonempty hs hf
  rw [lpNorm_one_eq_integral_norm h.1] at hb
  have h' := (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans hb)
  simpa [Fin.prod_univ_three,f,q,he'] using h'

theorem lpNorm_rpow_eq (hw : MemLp w (ENNReal.ofReal p) volume) (hn : ∀ x, 0 ≤ w x)
    (hp : 0 < p) :
    lpNorm w (ENNReal.ofReal p) volume ^ p = ∫ x, w x ^ p := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hw.1,ENNReal.toReal_ofReal hp.le,
    ← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp.ne',Real.rpow_one]
  exact integral_congr_ae (.of_forall fun x => by simp only [Real.norm_of_nonneg (hn _)])

end Curvature.Parabolic.Continuation.GN
