import Curvature.Connection.Temporal.Background
import Curvature.Connection.Temporal.DampedPowers
import Curvature.Connection.Temporal.Products
import Curvature.Elliptic.Space.Approximation

/-!
# The energy inequality for regularized powers

For `st:fd040-2:exterior-paths`. The equation extends to all energy functions by density. Testing
it with `z P(z)^(-θ)` bounds the weighted gradient `P(z)^(-θ/2) Dz` by the source and the sixth
norm of `z P(z)^(-θ/2)`. The Sobolev inequality closes this estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.EnergyTest

open Sobolev (Domain classicalGradient Gradient axis HasWeakGradient S₃)
open Elliptic (Mat)

/-- A weak equation in divergence form tested with compactly supported smooth functions holds for
every function in `L⁶` with weak gradient in `L²`. -/
theorem extend_test {F : Domain 3 → Domain 3} (hF : MemLp F 2 volume) {h : Domain 3 → ℝ}
    (hh : MemLp h (6/5) volume)
    (hw : ∀ v : Domain 3 → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, ⟪F x,classicalGradient v x⟫ = -∫ x, h x * v x)
    {v : Domain 3 → ℝ} {G : Domain 3 → Gradient 3 ℝ} (hv : HasWeakGradient ⊤ v G)
    (h₆ : MemLp v 6 volume) (hG : MemLp G 2 volume) :
    ∫ x, ⟪F x,G x⟫ = -∫ x, h x * v x := by
  obtain ⟨w,hc,hs,t₆,t₂⟩ := (sobolev_six hv h₆ hG).2
  have e₂ : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  have e₆ : (6/5:ℝ≥0∞)⁻¹ + 6⁻¹ = 1⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have m₆ (j : ℕ) : MemLp (w j) 6 volume := (hs j).continuous.memLp_of_hasCompactSupport (hc j)
  have m₂ (j : ℕ) : MemLp (classicalGradient (w j)) 2 volume :=
    Sobolev.classicalGradient_memLp ((hs j).of_le (by simp)) (hc j) 2
  let T : Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℝ := innerSL ℝ
  let T' : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have int₂ {G' : Domain 3 → Domain 3} (hG' : MemLp G' 2 volume) :
      Integrable (fun x => ⟪F x,G' x⟫) volume := by
    rw [← memLp_one_iff_integrable]
    exact ⟨hF.1.inner hG'.1,(bilinear_bound e₂ T hF.1 hG'.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2) hG'.2)⟩
  have int₆ {v' : Domain 3 → ℝ} (hv' : MemLp v' 6 volume) :
      Integrable (fun x => h x * v' x) volume := by
    rw [← memLp_one_iff_integrable]
    exact ⟨hh.1.mul hv'.1,(bilinear_bound e₆ T' hh.1 hv'.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2) hv'.2)⟩
  have l₂ : Tendsto (fun j => ∫ x, ⟪F x,classicalGradient (w j) x⟫) atTop
      (𝓝 (∫ x, ⟪F x,G x⟫)) := by
    refine tendsto_integral_of_L1' _ (int₂ hG).1 (.of_forall fun j => int₂ (m₂ j)) ?_
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖T‖ * eLpNorm F 2 volume) t₂
      (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.2.ne))
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun j => ?_
    have he : (fun x => ⟪F x,classicalGradient (w j) x⟫) - (fun x => ⟪F x,G x⟫) =
        fun x => T (F x) ((classicalGradient (w j) - G) x) :=
      funext fun x => (inner_sub_right _ _ _).symm
    rw [he]
    exact bilinear_bound e₂ T hF.1 ((m₂ j).1.sub hG.1)
  have l₆ : Tendsto (fun j => ∫ x, h x * w j x) atTop (𝓝 (∫ x, h x * v x)) := by
    refine tendsto_integral_of_L1' _ (int₆ h₆).1 (.of_forall fun j => int₆ (m₆ j)) ?_
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖T'‖ * eLpNorm h (6/5) volume) t₆
      (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.2.ne))
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun j => ?_
    have he : (fun x => h x * w j x) - (fun x => h x * v x) = fun x => T' (h x) ((w j - v) x) :=
      funext fun x => (mul_sub _ _ _).symm
    rw [he]
    exact bilinear_bound e₆ T' hh.1 ((m₆ j).1.sub h₆.1)
  exact tendsto_nhds_unique l₂ (l₆.neg.congr fun j => (hw _ (hs j) (hc j)).symm)

theorem smooth_weakGradient {v : Domain 3 → ℝ} (hv : ContDiff ℝ ∞ v) :
    HasWeakGradient ⊤ v (classicalGradient v) :=
  Elliptic.classical_weak_gradient (V := ℝ) hv

/-- Pointwise comparison of the two regularized powers. -/
theorem damped_compare {τ θ : ℝ} (hτ : 0 < τ) (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) :
    |damped τ θ y| ≤ |damped τ (θ/2) y| ^ ((1 - 2*θ) / (1 - θ)) := by
  have hP := base_pos hτ y
  have h₁ : 0 < 1 - θ := by linarith [hθ.2]
  set e := (1 - 2*θ) / (1 - θ) with he
  have he₀ : 0 < e := div_pos (by linarith [hθ.2]) h₁
  have he₁ : 1 - e = θ / (1 - θ) := by rw [he]; field_simp; ring
  have h₀ : 0 ≤ 1 - e := by rw [he₁]; exact div_nonneg hθ.1.le h₁.le
  have hy : |y| ≤ base τ y ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.abs_le_sqrt (sq_le_base τ y)
  rw [damped,damped,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hP.le _),
    abs_of_nonneg (Real.rpow_nonneg hP.le _),Real.mul_rpow (abs_nonneg _)
      (Real.rpow_nonneg hP.le _),← Real.rpow_mul hP.le]
  have h₂ : |y| ≤ |y| ^ e * base τ y ^ ((1/2:ℝ) * (1 - e)) := by
    rw [Real.rpow_mul hP.le]
    calc |y| = |y| ^ e * |y| ^ (1 - e) := by
          rw [← Real.rpow_add_of_nonneg (abs_nonneg _) he₀.le h₀,add_sub_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hy h₀)
          (Real.rpow_nonneg (abs_nonneg _) _)
  refine (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hP.le _)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hP]
  congr 2
  rw [he₁,he]
  field_simp
  ring

section Step

variable {ℓ L : ℝ} {Q : Domain 3 → Mat} {z h : Domain 3 → ℝ}

theorem flux_measurable (hQ : ∀ i j, Measurable fun x => Q x i j) {G : Domain 3 → Domain 3}
    (hG : Measurable G) : Measurable fun x => euclideanOperator (Q x) (G x) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  change Measurable fun x => ∑ j, Q x i j * G x j
  exact Finset.measurable_fun_sum _ fun j _ => (hQ i j).mul
    ((PiLp.continuous_apply 2 _ j).measurable.comp hG)

/-- The weighted gradient `P(z)^(-θ/2) Dz`. -/
def weighted (τ θ : ℝ) (z : Domain 3 → ℝ) (x : Domain 3) : Gradient 3 ℝ :=
  base τ (z x) ^ (-(θ/2)) • classicalGradient z x

theorem weighted_mem {τ θ : ℝ} (hτ : 0 < τ) (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hz : ContDiff ℝ ∞ z)
    (h₂ : MemLp (classicalGradient z) 2 volume) : MemLp (weighted τ θ z) 2 volume := by
  have hc : Continuous (weighted τ θ z) := by
    refine Continuous.smul (Continuous.rpow_const ?_ fun x => Or.inl (base_pos hτ _).ne')
      (gradient_continuous hz)
    exact continuous_const.add (hz.continuous.pow 2)
  refine h₂.of_le_mul (c := (τ ^ 2) ^ (-(θ/2))) hc.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (base_pos hτ _).le _)]
  exact mul_le_mul_of_nonneg_right (base_rpow hτ (by linarith [hθ.1]) _) (norm_nonneg _)

/-- The Sobolev inequality for `z P(z)^(-θ/2)`. -/
theorem sobolev_step {τ θ : ℝ} (hτ : 0 < τ) (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hz : ContDiff ℝ ∞ z)
    (h₆ : MemLp z 6 volume) (h₂ : MemLp (classicalGradient z) 2 volume) :
    (eLpNorm (fun x => damped τ (θ/2) (z x)) 6 volume).toReal ≤
      S₃ * (eLpNorm (weighted τ θ z) 2 volume).toReal := by
  have hκ : θ/2 ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  obtain ⟨hs,m₆,m₂⟩ := damped_energy hτ hκ hz h₆ h₂
  have hb := (Sobolev.sobolev_three (smooth_weakGradient hs) m₂ (.inl m₆)).2
  have hd : eLpNorm (classicalGradient fun x => damped τ (θ/2) (z x)) 2 volume ≤
      eLpNorm (weighted τ θ z) 2 volume := by
    refine eLpNorm_mono fun x => ?_
    rw [gradient_damped hτ _ hz,weighted,norm_smul,norm_smul]
    obtain ⟨_,h₁,h₀⟩ := slope_bounds hτ hκ (z x)
    rw [Real.norm_of_nonneg h₀,Real.norm_of_nonneg (Real.rpow_nonneg (base_pos hτ _).le _)]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have hw := weighted_mem hτ hθ hz h₂
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.2.ne)
    (hb.trans (mul_le_mul_right hd _))).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal Sobolev.S₃_pos.le]

/-- The equation tested with `z P(z)^(-θ)`. -/
theorem energy_step (hℓ : 0 < ℓ) (hQ : ∀ i j, Measurable fun x => Q x i j)
    (hlow : ∀ x (v : Domain 3), ℓ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (Q x) v,v⟫)
    (hup : ∀ x, ‖euclideanOperator (Q x)‖ ≤ L) (hz : ContDiff ℝ ∞ z) (h₆ : MemLp z 6 volume)
    (h₂ : MemLp (classicalGradient z) 2 volume) (hh : MemLp h (6/5) volume)
    (hw : ∀ v : Domain 3 → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, ⟪euclideanOperator (Q x) (classicalGradient z x),classicalGradient v x⟫ =
        -∫ x, h x * v x)
    {τ θ : ℝ} (hτ : 0 < τ) (hθ : θ ∈ Ioo (0:ℝ) (1/2)) {p p' : ℝ≥0∞} (he : p⁻¹ + p'⁻¹ = 1⁻¹)
    (he' : p' * ENNReal.ofReal ((1 - 2*θ) / (1 - θ)) = 6) (hp : MemLp h p volume) :
    ℓ * (1 - 2*θ) * (eLpNorm (weighted τ θ z) 2 volume).toReal ^ 2 ≤
      (eLpNorm h p volume).toReal *
        (eLpNorm (fun x => damped τ (θ/2) (z x)) 6 volume).toReal ^ ((1 - 2*θ) / (1 - θ)) := by
  have hκ : θ ∈ Icc (0:ℝ) (1/2) := ⟨hθ.1.le,hθ.2.le⟩
  have hκ' : θ/2 ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
  have hθ₂ : 0 < 1 - 2*θ := by linarith [hθ.2]
  set e := (1 - 2*θ) / (1 - θ)
  have he₀ : 0 < e := div_pos hθ₂ hθ₁
  let F : Domain 3 → Domain 3 := fun x => euclideanOperator (Q x) (classicalGradient z x)
  have hF : MemLp F 2 volume := by
    refine h₂.of_le_mul (c := L) (flux_measurable hQ (gradient_continuous hz).measurable
      ).aestronglyMeasurable (.of_forall fun x => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hup x) (norm_nonneg _))
  obtain ⟨hs,m₆,m₂⟩ := damped_energy hτ hκ hz h₆ h₂
  obtain ⟨hs',m₆',_⟩ := damped_energy hτ hκ' hz h₆ h₂
  have ht := extend_test hF hh hw (smooth_weakGradient hs) m₆ m₂
  have hW := weighted_mem hτ hθ hz h₂
  have hi : Integrable (fun x => ⟪F x,classicalGradient (fun x => damped τ θ (z x)) x⟫) volume := by
    rw [← memLp_one_iff_integrable]
    refine ⟨hF.1.inner m₂.1,(bilinear_bound (p₁ := 2) (p₂ := 2) (p := 1)
      (by rw [ENNReal.inv_two_add_inv_two,inv_one]) (innerSL ℝ) hF.1 m₂.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2) m₂.2)⟩
  have hl : ℓ * (1 - 2*θ) * (eLpNorm (weighted τ θ z) 2 volume).toReal ^ 2 ≤
      ∫ x, ⟪F x,classicalGradient (fun x => damped τ θ (z x)) x⟫ := by
    rw [Sobolev.eLpNorm_two_sq hW,← integral_const_mul]
    refine integral_mono (((memLp_two_iff_integrable_sq_norm hW.1).mp hW).const_mul _) hi
      fun x => ?_
    have hP := base_pos hτ (z x)
    have hb := (slope_bounds hτ hκ (z x)).1
    have hq := hlow x (classicalGradient z x)
    have hr₀ : 0 ≤ base τ (z x) ^ (-θ) := Real.rpow_nonneg hP.le _
    have hq₀ : 0 ≤ ℓ * ‖classicalGradient z x‖ ^ 2 := by positivity
    change ℓ * (1 - 2*θ) * ‖weighted τ θ z x‖ ^ 2 ≤ _
    rw [gradient_damped hτ θ hz,real_inner_smul_right,weighted,norm_smul,mul_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg hP.le _),← Real.rpow_natCast,← Real.rpow_mul hP.le,
      show -(θ/2) * ((2:ℕ):ℝ) = -θ by push_cast; ring]
    calc ℓ * (1 - 2*θ) * (base τ (z x) ^ (-θ) * ‖classicalGradient z x‖ ^ 2) =
        (1 - 2*θ) * base τ (z x) ^ (-θ) * (ℓ * ‖classicalGradient z x‖ ^ 2) := by ring
      _ ≤ slope τ θ (z x) * (ℓ * ‖classicalGradient z x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hb hq₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (slope_bounds hτ hκ (z x)).2.2
  refine (hl.trans_eq ht).trans ?_
  have hm : AEStronglyMeasurable (fun x => ‖damped τ (θ/2) (z x)‖ ^ e) volume :=
    (hs'.continuous.norm.rpow_const fun _ => Or.inr he₀.le).aestronglyMeasurable
  have hn : eLpNorm (fun x => h x * damped τ θ (z x)) 1 volume ≤ eLpNorm h p volume *
      eLpNorm (fun x => damped τ (θ/2) (z x)) 6 volume ^ e := by
    rw [← he',← eLpNorm_norm_rpow _ he₀]
    refine (eLpNorm_mono fun x => ?_).trans (holder_bound (B := fun a b : ℝ => a * b) he
      (fun a b => (norm_mul a b).le) hp.1 hm)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left (damped_compare hτ hθ (z x)) (norm_nonneg _)
  have hf : eLpNorm h p volume * eLpNorm (fun x => damped τ (θ/2) (z x)) 6 volume ^ e ≠ ⊤ :=
    ENNReal.mul_ne_top hp.2.ne (ENNReal.rpow_ne_top_of_nonneg he₀.le m₆'.2.ne)
  have hi' : Integrable (fun x => h x * damped τ θ (z x)) volume :=
    memLp_one_iff_integrable.mp ⟨hh.1.mul m₆.1,hn.trans_lt hf.lt_top⟩
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hi'.1,← eLpNorm_one_eq_lintegral_enorm]
  refine (ENNReal.toReal_mono hf hn).trans_eq ?_
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow]

end Step

end Curvature.Connection.Temporal.EnergyTest
