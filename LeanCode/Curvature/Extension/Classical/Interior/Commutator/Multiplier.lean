import Curvature.Extension.Classical.Interior.Commutator.Defs

/-!
# Uniform bounds on the rescaled shell multipliers

On a neighbourhood of the larger shell the angular cutoff at scale
`R ≥ 4` coincides with the one at scale four. Only derivatives of
the radial cutoff cost inverse powers of the shell separation.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Extension.Classical.Interior

variable {H : Shell} {x : X} {R t s : ℝ} {m : ℕ}

theorem theta_rescaled (χ : Radial.Transition) (a : Radial.Dir) (hR : 4 ≤ R)
    (hx : x ∈ H.larger.carrier) :
    (fun y : X => Radial.theta χ a (R • y)) =ᶠ[𝓝 x]
      fun y => Radial.theta χ a ((4:ℝ) • y) := by
  have hh : (5:ℝ)/12 < ‖x‖ := H.larger.left.trans_le hx.1
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hh] with y hy
  have h (r : ℝ) (hr : 4 ≤ r) : Radial.theta χ a (r • y) = Radial.angular χ a y := by
    have hr' : 0 < r := by linarith
    have h₀ : 1 < ‖r • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr'.le]
      have h₁ : (5:ℝ)/12 < ‖y‖ := hy
      nlinarith
    exact (Radial.theta_eq_angular χ a h₀).eq_of_nhds.trans (Radial.angular_scale χ a hr' y)
  exact (h _ hR).trans (h _ le_rfl).symm

theorem theta_rescaled_bound (χ : Radial.Transition) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {H : Shell} {R : ℝ}, 4 ≤ R → ∀ a : Radial.Dir, ∀ x ∈ H.larger.carrier,
      ‖iteratedFDeriv ℝ n (fun y : X => Radial.theta χ a (R • y)) x‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := Radial.uniform_theta_derivative_bound χ n
  refine ⟨4 ^ n * C, by positivity, fun {H R} hR a x hx => ?_⟩
  rw [((theta_rescaled χ a hR hx).iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_comp_const_smul _ ((Radial.theta_smooth χ a).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

theorem inv_gap_mono (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t < s) {i : ℕ} (hi : i ≤ m) :
    ((s-t)^i)⁻¹ ≤ ((s-t)^m)⁻¹ := by
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (pow_pos (sub_pos.mpr hts) m)
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hts.le) (by linarith) hi

theorem localMultiplier_bound (H : Shell) (χ : Radial.Transition) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R t s : ℝ}, 4 ≤ R → 0 ≤ t → s ≤ 1 → t < s →
    ∀ a : Radial.Dir, ∀ x ∈ H.larger.carrier,
      ‖iteratedFDeriv ℝ m (localMultiplier H t s χ R a) x‖ ≤ C * ((s-t)^m)⁻¹ := by
  choose L hL hl using H.lowCut_bound
  choose A hA ha using theta_rescaled_bound χ
  refine ⟨∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * L i * A (m-i),
    Finset.sum_nonneg fun i _ => by have := hL i; have := hA (m-i); positivity, ?_⟩
  intro R t s hR ht hs hts a x hx
  have hd : ContDiff ℝ ∞ (fun y : X => Radial.theta χ a (R • y)) :=
    (Radial.theta_smooth χ a).comp (by change ContDiff ℝ ∞ (fun y : X => R • y); fun_prop)
  refine (norm_iteratedFDeriv_mul_le (H.lowCut_smooth t s) hd x
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc := (hl i t s ht hs hts x).trans
    (mul_le_mul_of_nonneg_left (inv_gap_mono ht hs hts hi') (hL i).le)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (m.choose i)))
    (ha _ hR a x hx) (norm_nonneg _) (by
      have := hL i; have := sub_pos.mpr hts; positivity)).trans_eq ?_
  ring

end Curvature.Extension.Classical.Interior
