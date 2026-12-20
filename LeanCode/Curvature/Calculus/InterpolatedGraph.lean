import Curvature.Calculus.ScaledGraph

/-!
# Interpolation and the graph composition bound

For `st:classical-extension:smooth`, normalize each derivative of the
seed by a common scale. This preserves the sum of the orders in each
partition. The constant is chosen independently of both data sizes.
-/

open Filter Metric Set Finset Curvature.Hilbert.ImplicitBall
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {u : E → P} {f : Domain E P → F} {τ δ D C : ℝ}

def interpolationScale (δ D : ℝ) (m : ℕ) := (δ / D) ^ (1 / (m : ℝ))

theorem normalize_input (hδ : 0 < δ) (hD : 0 < D) (i : ℕ) :
    interpolationScale δ D m ^ i *
      (C * δ ^ (1 - (i : ℝ) / m) * D ^ ((i : ℝ) / m)) = C * δ := by
  rw [interpolationScale, ← Real.rpow_mul_natCast (div_nonneg hδ.le hD.le),
    show 1 / (m:ℝ) * i = (i:ℝ) / m by ring, Real.div_rpow hδ.le hD.le, Real.rpow_sub hδ, Real.rpow_one]
  have h₁ := Real.rpow_pos_of_pos hδ ((i:ℝ) / m)
  have h₂ := Real.rpow_pos_of_pos hD ((i:ℝ) / m)
  field_simp

theorem restore_bound (hm : 1 ≤ m) (hδ : 0 < δ) (hD : δ ≤ D) {n : ℕ} (hn : n ≤ m)
    {A B : ℝ} (hb : 0 ≤ B) (h : interpolationScale δ D m ^ n * B ≤ A * δ) :
    B ≤ A * D := by
  have hd := hδ.trans_le hD
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hs : interpolationScale δ D m ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hd).mpr hD) (by positivity)
  have he : interpolationScale δ D m ^ m = δ / D := by
    rw [interpolationScale, ← Real.rpow_mul_natCast (div_nonneg hδ.le hd.le),
      one_div_mul_cancel hm'.ne', Real.rpow_one]
  have hl := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by unfold interpolationScale; positivity) hs hn) hb).trans h
  rw [he, div_mul_eq_mul_div, div_le_iff₀ hd] at hl
  exact le_of_mul_le_mul_left (by linarith : δ * B ≤ δ * (A * D)) hδ

theorem interpolated_graph (hf : ContDiffOn ℝ ∞ f (ball 0 τ))
    (hf₀ : ∀ t, pair t (0 : P) ∈ ball 0 τ → f (pair t 0) = 0)
    (hb : BoundedJets f (ball 0 τ)) (hτ : 0 < τ) (hm : 1 ≤ m) (hc : 1 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : E → P), ContDiffAt ℝ ∞ u 0 → graph u 0 ∈ ball 0 τ →
      ∀ δ D : ℝ, 0 < δ → δ ≤ 1 → δ ≤ D →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i u 0‖ ≤ C * δ ^ (1 - (i : ℝ) / m) * D ^ ((i : ℝ) / m)) →
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (f ∘ graph u) 0‖ ≤ B * D := by
  obtain ⟨A,hA⟩ := hb
  let B := |A 1| * C + ∑ j ∈ range (m+1), |comparison A C j|
  have hc' := zero_le_one.trans hc
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB, fun u hu hg δ D hδ hs hD h n hn => ?_⟩
  have hd := hδ.trans_le hD
  let r := interpolationScale δ D m
  have hr : 0 ≤ r := by unfold r interpolationScale; positivity
  have hr' : r ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hd).mpr hD) (by positivity)
  have hu' (i : ℕ) (hi : i ≤ m) : r ^ i * ‖iteratedFDeriv ℝ i u 0‖ ≤ C * δ :=
    (mul_le_mul_of_nonneg_left (h i hi) (pow_nonneg hr i)).trans_eq (normalize_input hδ hd i)
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · have hs₀ := hu' 0 (Nat.zero_le _)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hs₀
    rw [norm_iteratedFDeriv_zero, Function.comp_apply]
    have h₀ : (0 : Domain E P) ∈ ball 0 τ := mem_ball_self hτ
    have hz : f 0 = 0 := hf₀ 0 h₀
    have he := (convex_ball (0 : Domain E P) τ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := f) (C := A 1)
      (fun x hx => ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)))
      (fun x hx => by simpa only [norm_iteratedFDeriv_one] using hA 1 x hx) h₀ hg
    rw [hz, sub_zero, sub_zero] at he
    have hnorm : ‖graph u 0‖ ≤ C * D := by
      rw [graph, pair_norm, norm_zero, zero_add]
      exact hs₀.trans (mul_le_mul_of_nonneg_left hD hc')
    apply he.trans
    have hlow : |A 1| * C ≤ B := le_add_of_nonneg_right
      (sum_nonneg fun _ _ => abs_nonneg _)
    exact (mul_le_mul (le_abs_self _) hnorm (norm_nonneg _) (abs_nonneg _)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hlow hd.le))
  · have hJ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    have he := scaled_graph hf hf₀ hA (hu.of_le hJ) hg hτ hr hr' hc' hδ.le hs hn'
      (fun i hi => hu' i (hi.trans hn))
    have hlow : comparison A C n ≤ B :=
      (le_abs_self _).trans ((single_le_sum (f := fun j => |comparison A C j|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega : n < m + 1))).trans
          (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hc')))
    exact (restore_bound hm hδ hD hn (norm_nonneg _) he).trans
      (mul_le_mul_of_nonneg_right hlow hd.le)

end Curvature.Calculus
