import Curvature.FIO.Oscillation.Parts

/-!
# Uniform compact-amplitude nonstationary phase

For `fio:oscillation`, the multiplication and differentiation steps
do not enlarge the support. The induction below allows any finite
number n of integrations by parts and requires only n+1 directional
derivatives of the phase in the estimates.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Oscillation
open Initial.PhaseExponential (e)

set_option maxHeartbeats 480000

variable {v : X} {P : X → ℝ} {u : X → ℂ} {L c A B : ℝ} {K : Set X} {n : ℕ}

def amplitudeCost (c A : ℝ) : ℕ → ℝ → ℝ
  | 0, B => B
  | n+1, B => amplitudeCost c A n (2^(n+1)*invCost c A (n+1)*B)

theorem nonstationary (hK : IsCompact K) (hk : tsupport u ⊆ K) (hv : ‖v‖ = 1)
    (hu : Control v u n B) (hp : ContDiff ℝ ∞ P) (hL : 0 < L)
    (hc : 0 < c) (hl : ∀ x, c*L ≤ dir v P x)
    (h : ∀ j ≤ n, ∀ x, ‖(dir v)^[j+1] P x‖ ≤ A*L) :
    L^n * ‖integral P u‖ ≤ amplitudeCost c A n B * volume.real K := by
  induction n generalizing u B with
  | zero =>
    rw [pow_zero,one_mul,amplitudeCost]
    exact integral_le hK hk hu.value P
  | succ n ih =>
    let w := (rate v P L)⁻¹
    have hw := (rate_control hL hp h).inverse hc (rate_lower hL hl)
    have hs : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) hk
    have hs' : tsupport (dir v (w*u)) ⊆ K :=
      (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_mul_subset_right.trans hk)
    rw [pow_succ,mul_assoc,advance hv hp hL hc hl hw.smooth hu.smooth hs,amplitudeCost]
    exact ih hs' (hw.mul hu).next fun j hj => h j (hj.trans (Nat.le_succ n))

theorem amplitude_bound (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : X, ‖v‖ = 1 → Control v u n B := by
  have hc : IsCompact (tsupport u) := hk
  choose b hb using fun j : ℕ => hc.exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).continuousOn
  refine ⟨1 + ∑ j ∈ Finset.range (n+1), |b j|,by positivity,fun v hv => ⟨hu,?_⟩⟩
  intro j hj x
  refine (directional_le hv hu j x).trans ?_
  by_cases hx : x ∈ tsupport u
  · exact (hb j x hx).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (show j < n+1 by omega))).trans (le_add_of_nonneg_left zero_le_one)))
  have hz : x ∉ tsupport (iteratedFDeriv ℝ j u) := fun h => hx (tsupport_iteratedFDeriv_subset j h)
  rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  positivity

private theorem combine_power {t B C : ℝ} (n : ℕ) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h₀ : t ≤ B) (h₁ : 1 ≤ L → L^n*t ≤ C) :
    t ≤ 2^n * (1 + |B| + |C|) * ((1+L)^n)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total L 1 with hl | hl
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+L ≤ 2) n)
      (h₀.trans (by linarith [le_abs_self B,abs_nonneg C])) ht (by positivity)
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+L ≤ 2*L) n) ht
  rw [mul_pow,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((h₁ hl).trans (by linarith [le_abs_self C,abs_nonneg B])) (by positivity))

/-- The constant is chosen before the direction, the scale and the phase. -/
theorem compact_decay (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)
    (n : ℕ) (hc : 0 < c) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : X → ℝ) (L : ℝ), ContDiff ℝ ∞ P → 0 ≤ L →
      (1 ≤ L → ∃ v : X, ‖v‖ = 1 ∧ (∀ x, c*L ≤ dir v P x) ∧
        ∀ j ≤ n, ∀ x, ‖(dir v)^[j+1] P x‖ ≤ A*L) →
      ‖integral P u‖ ≤ C * ((1+L)^n)⁻¹ := by
  obtain ⟨B,hB,hb⟩ := amplitude_bound hu hk n
  let V := volume.real (tsupport u)
  refine ⟨2^n * (1 + |B * V| + |amplitudeCost c A n B * V|),by positivity,?_⟩
  intro P L hp hL h
  have h₀ := integral_le hk (Subset.refl _) (hb (EuclideanSpace.single 0 1) (by simp)).value P
  refine combine_power n (norm_nonneg _) hL h₀ ?_
  intro h₁
  obtain ⟨v,hv,hl,hh⟩ := h h₁
  exact nonstationary hk (Subset.refl _) hv (hb v hv) hp (zero_lt_one.trans_le h₁) hc hl hh

end Curvature.FIO.Oscillation
