import Curvature.Extension.Classical.Boundary.Seed.Words

/-!
# Interpolation bounds for the translated seed path

Proposition 42.9 (`st:classical-extension:smooth`, part08.tex lines
814–854). The derivatives here act on the translated path in the
original Hilbert norm. None of the weights change with the derivative
order. We estimate the full operator norm, including the two endpoints
of the interpolation interval.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Weighted Sobolev

private theorem extended_bound (c : Choices) (s : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : X → Sym), Ball.SmoothData f → ∀ D : ℝ≥0∞, D < ⊤ →
      unweightedNorm (B 1) s f ≤ D →
      2 ^ s * (unweightedNorm ⊤ s (Ball.extend c.width f)).toReal ≤ C * D.toReal := by
  obtain ⟨A, hA, h⟩ := Ball.all_orders.{0} c.width_range.1 c.width_range.2 s
  refine ⟨2 ^ s * A, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA,
    fun f hf D hD hD' => ?_⟩
  have hb := (h f hf).trans (mul_le_mul_right hD' _)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hA)] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem component_bound (c : Choices) (s m : ℕ) (hm : 1 ≤ m)
    (u : Data → X → Sym) (hu : ∀ d, Ball.SmoothData (u d))
    (hD : ∀ d i, unweightedNorm (B 1) (s+i) (u d) ≤ d.D i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : Data) (j : ℕ), j ≤ m →
      (unweightedNorm ⊤ (s+j) (Ball.extend c.width (u d))).toReal ≤
        C * d.δ.toReal ^ (1 - (j:ℝ)/m) * (d.D m).toReal ^ ((j:ℝ)/m) := by
  obtain ⟨C₀, hC₀, h₀⟩ := extended_bound c s
  obtain ⟨C₁, hC₁, h₁⟩ := extended_bound c (s+m)
  let C := max C₀ C₁
  have hC : 1 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C, hC, fun d j hj => ?_⟩
  have ha := (h₀ _ (hu d) _ d.δ_finite (hD d 0)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) ENNReal.toReal_nonneg)
  have hb := (h₁ _ (hu d) _ (d.D_finite m) (hD d m)).trans
    (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) ENNReal.toReal_nonneg)
  have hf := fun i => Ball.memSobolev_extend c.width_range.1 c.width_range.2 (hu d) i
  have hθ : 0 ≤ (j:ℝ)/m := by positivity
  have hθ' : 0 ≤ 1 - (j:ℝ)/m := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (show 0 < m from hm) : 0 < (m:ℝ))).mpr (by exact_mod_cast hj))
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine (integer_interpolation hf s hm hj).trans ?_
  have h := mul_le_mul (Real.rpow_le_rpow (by positivity) ha hθ')
    (Real.rpow_le_rpow (by positivity) hb hθ) (by positivity)
    (Real.rpow_nonneg (mul_nonneg hC'.le ENNReal.toReal_nonneg) _)
  apply h.trans_eq
  rw [Real.mul_rpow hC'.le ENNReal.toReal_nonneg, Real.mul_rpow hC'.le ENNReal.toReal_nonneg,
    mul_mul_mul_comm, ← Real.rpow_add hC', sub_add_cancel, Real.rpow_one, mul_assoc]

private theorem pair_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : Pair E F) : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg u.fst) (norm_nonneg u.snd)]⟩

attribute [local instance] Residual.pairReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

theorem seed_word_bound (c : Choices) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Data) (j : ℕ), j ≤ m → ∀ σ : Fin j → Spatial,
      ‖Interior.jet (axis ∘ σ) (seedPath c d) 0‖ ≤
        C * d.δ.toReal ^ (1 - (j:ℝ)/m) * (d.D m).toReal ^ ((j:ℝ)/m) := by
  obtain ⟨A, hA, h₁⟩ := component_bound c 2 m hm Data.perturbation Data.perturbation_data
    (fun d i => by rw [Nat.add_comm 2 i]; exact le_self_add)
  obtain ⟨B, hB, h₂⟩ := component_bound c 1 m hm Data.k Data.k_data
    (fun d i => by rw [Nat.add_comm 1 i]; exact le_add_self)
  have ha := lowFactor_nonneg 2 (-1/2)
  have hb := lowFactor_nonneg 1 (-3/2)
  refine ⟨lowFactor 2 (-1/2) * A + lowFactor 1 (-3/2) * B, by positivity, fun d j hj σ => ?_⟩
  obtain ⟨he, he'⟩ := seedPath_jets c d (axis ∘ σ)
  have hq := shifted_ordered_bound (d.qFree_smooth c) (q_compact c d)
    ((d.qFree_support c).trans (support_narrow c)) σ he
  have hk := shifted_ordered_bound (d.kFree_smooth c) (k_compact c d)
    ((d.kFree_support c).trans (support_narrow c)) σ he'
  have hu := hq.trans (mul_le_mul_of_nonneg_left (h₁ d j hj) ha)
  have hv := hk.trans (mul_le_mul_of_nonneg_left (h₂ d j hj) hb)
  refine (pair_norm_le _).trans ((add_le_add hu hv).trans_eq ?_)
  ring

private theorem jet_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) {j : ℕ} {D : ℝ} (h : ∀ σ : Fin j → Spatial, ‖Interior.jet (axis ∘ σ) f 0‖ ≤ D) :
    ‖iteratedFDeriv ℝ j f 0‖ ≤ (3:ℝ)^j * D := by
  apply (Sobolev.opNorm_le_sum_coords _).trans
  exact (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ)).trans_eq (by simp [Spatial])

private abbrev jetNormInstance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Norm (X [×j]→L[ℝ] E) := inferInstance

/-- The standard multilinear operator norm on the explicit product space. -/
scoped instance seedJetNorm (j : ℕ) : Norm (X [×j]→L[ℝ] P) := jetNormInstance P j

theorem seedPath_bound (c : Choices) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : Data) (j : ℕ), j ≤ m →
      ‖iteratedFDeriv ℝ j (seedPath c d) 0‖ ≤
        C * d.δ.toReal ^ (1 - (j:ℝ)/m) * (d.D m).toReal ^ ((j:ℝ)/m) := by
  obtain ⟨A, hA, ha⟩ := seed_word_bound c m hm
  let C := max 1 ((3:ℝ)^m * A)
  refine ⟨C, le_max_left _ _, fun d j hj => ?_⟩
  let a := d.δ.toReal ^ (1 - (j:ℝ)/m)
  let b := (d.D m).toReal ^ ((j:ℝ)/m)
  have h₁ : 0 ≤ a := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have h₂ : 0 ≤ b := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hh := jet_norm_le (seedPath c d) (ha d j hj)
  refine hh.trans ?_
  calc
    _ = (3:ℝ)^j * A * a * b := by simp only [a, b, mul_assoc]
    _ ≤ C * a * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA).trans
        (le_max_right _ _)) h₁) h₂

end Curvature.Extension.Classical.Boundary
