import Curvature.Harmonic.DifferenceFourier.Norm

/-!
# Recovering weak derivatives from bounded differences

For `sc:harmonic:ricci-flat-smooth`, step 4, only the diagonal Hessian
entry in the direction of the difference is needed. Take the Fatou
limit of its explicit multiplier against a fixed representative of
the original Fourier transform. Thus no simultaneous choice of
representatives for uncountably many step sizes is involved.
-/

open Filter MeasureTheory
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.RicciCoordinates.Difference
open Sobolev

variable {f : Scalar} {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}
    {e : Fin 3} {h : ℝ} {m : ℕ}

theorem scalarFourier_diagonal (hf : MemLp f 2 volume)
    (w : Jet₂ (delta e h m f) F H) :
    (scalarFourier (w.second e e) : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => (diffSymbol e h ξ ^ m * derivSymbol e ξ ^ 2) • scalarFourier hf ξ) := by
  filter_upwards [scalarFourier_deriv e (w.first e) (w.second e e) (w.weak₂ e e),
    scalarFourier_deriv e w.mem (w.first e) (w.weak₁ e),
    scalarFourier_delta hf e h m] with ξ h₂ h₁ h₀
  rw [h₂, h₁, h₀, smul_smul, smul_smul, sq, mul_comm _ (diffSymbol e h ξ ^ m)]

/-- Fatou along a positive sequence of step sizes controls the pure
derivative of order m+2 on the Fourier side. -/
theorem memLp_pure_of_delta (m : ℕ) (hf : MemLp f 2 volume) (e : Fin 3)
    {F : ℝ → Fin 3 → Scalar} {H : ℝ → Fin 3 → Fin 3 → Scalar}
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), Jet₂ (delta e t m f) (F t) (H t))
    (hH : Uniform volume 2 (fun t => H t e e)) :
    MemLp (fun ξ => derivSymbol e ξ ^ (m+2) • scalarFourier hf ξ) 2 volume := by
  let A (t : ℝ) (ξ : X 3) :=
    (diffSymbol e t ξ ^ m * derivSymbol e ξ ^ 2) • scalarFourier hf ξ
  obtain ⟨C,hC,hb⟩ := hH
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), eLpNorm (A t) 2 volume ≤ ENNReal.ofReal C := by
    filter_upwards [hw,hb] with t ht ht'
    rw [← eLpNorm_congr_ae (scalarFourier_diagonal hf ht)]
    apply (ENNReal.le_ofReal_iff_toReal_le (Lp.memLp _).2.ne hC).mpr
    rw [← Lp.norm_def, norm_scalarFourier]
    exact ht'.2.trans_eq (mul_one C)
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have hm (i : ℕ) : AEStronglyMeasurable (A (s i)) volume := by
    have hc : Continuous (fun ξ => diffSymbol e (s i) ξ ^ m * derivSymbol e ξ ^ 2) := by
      unfold diffSymbol derivSymbol
      fun_prop
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have ht : ∀ᵐ ξ ∂volume, Tendsto (fun i => A (s i) ξ) atTop
      (𝓝 (derivSymbol e ξ ^ (m+2) • scalarFourier hf ξ)) := by
    filter_upwards with ξ
    rw [pow_add]
    exact ((((tendsto_diffSymbol e ξ).comp hs).pow m).mul_const _).smul_const _
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm ht,?_⟩
  apply lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ ht)
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine liminf_le_of_le (h := ?_)
  intro b hb'
  obtain ⟨i,hi,hi'⟩ := (hb'.and (hs.eventually hn)).exists
  exact hi.trans hi'

private theorem weight_pow_le_pure (n : ℕ) (ξ : X 3) :
    weight ξ ^ n ≤ 2 ^ n * (1 + ∑ a, ‖derivSymbol a ξ‖ ^ n) := by
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a => ‖derivSymbol a ξ‖) Finset.univ_nonempty
  let M := max 1 ‖derivSymbol e ξ‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hsum : (∑ a, (2 * π * ξ a) ^ 2) ≤ 3 * M ^ 2 := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun a => (2 * π * ξ a) ^ 2)
      (M ^ 2) (fun a ha => by
        rw [← sq_abs, ← Real.norm_eq_abs, ← norm_derivSymbol]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hmax a ha).trans (le_max_right _ _)) _)
    simpa [nsmul_eq_mul] using h
  have hw : weight ξ ≤ 2 * M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [weight_sq_coordinates]
    nlinarith
  refine (pow_le_pow_left₀ (weight_pos ξ).le hw n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖derivSymbol e ξ‖ 1 with h | h
  · rw [show M = 1 from max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  · rw [show M = ‖derivSymbol e ξ‖ from max_eq_right h]
    exact (Finset.single_le_sum (f := fun a => ‖derivSymbol a ξ‖ ^ n)
      (fun _ _ => by positivity) he).trans (le_add_of_nonneg_left zero_le_one)

/-- The three pure multipliers control the whole Sobolev weight, with
the unweighted L² hypothesis providing the low-frequency term. -/
theorem regular_of_pure (n : ℕ) (hf : MemLp f 2 volume)
    (hp : ∀ e : Fin 3, MemLp (fun ξ => derivSymbol e ξ ^ n • scalarFourier hf ξ) 2 volume) :
    Regular n f := by
  refine ⟨hf, (real_hasL2Partials_iff _ _).mpr ?_⟩
  have hg := (Lp.memLp (scalarFourier hf)).norm.add
    (memLp_finsetSum Finset.univ (fun e _ => (hp e).norm))
  have hc : Continuous (fun ξ : X 3 => weight ξ ^ n) := continuous_weight.pow _
  apply hg.of_le_mul (c := 2 ^ n) (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
  filter_upwards with ξ
  change ‖weight ξ ^ n • scalarFourier hf ξ‖ ≤ 2 ^ n *
    ‖‖scalarFourier hf ξ‖ + ∑ e, ‖derivSymbol e ξ ^ n • scalarFourier hf ξ‖‖
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (weight_pos ξ).le _),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_right (weight_pow_le_pure n ξ) (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
  simp only [norm_smul, norm_pow, le_refl]

/-- Difference criterion for the induction step. Each coordinate may
use its own eventual bound and its own ordered weak jets. -/
theorem regular_of_delta (m : ℕ) {f : Scalar} (hf : MemLp f 2 volume)
    (h : ∀ e : Fin 3, ∃ (F : ℝ → Fin 3 → Scalar) (H : ℝ → Fin 3 → Fin 3 → Scalar),
      (∀ᶠ t in 𝓝[>] (0:ℝ), Jet₂ (delta e t m f) (F t) (H t)) ∧
        Uniform volume 2 (fun t => H t e e)) : Regular (m+2) f := by
  apply regular_of_pure _ hf
  intro e
  obtain ⟨F,H,hw,hH⟩ := h e
  exact memLp_pure_of_delta m hf e hw hH

end Curvature.RicciCoordinates.Difference
