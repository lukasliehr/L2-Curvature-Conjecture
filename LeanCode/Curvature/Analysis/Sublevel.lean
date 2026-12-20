import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite sum over angular sublevels

Lemma 101.11 (`st:dispersive:layer-cake`, part15.tex, lines 3238–3285).
The index `i` of the finite sum starts at zero, with weight `a_{i+1}` in the paper.
The extra constant outside the sum controls the entire unbounded tail.
-/

open MeasureTheory Finset

namespace Curvature

variable {X : Type*}

namespace Sublevel

private noncomputable def profile (t : ℝ) : ℝ := 4 / (4 + t ^ 2)

private lemma profile_nonneg (t : ℝ) : 0 ≤ profile t := by
  unfold profile
  positivity

private lemma profile_le {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : profile u ≤ profile t := by
  unfold profile
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr

private lemma drop_nonneg (i : ℕ) : 0 ≤ profile i - profile (i + 1 : ℕ) := by
  exact sub_nonneg.mpr (profile_le (by positivity) (by simp))

private noncomputable def layer (r : X → ℝ) (i : ℕ) : X → ℝ :=
  {x | r x ≤ (i + 1 : ℕ)}.indicator (fun _ => profile i - profile (i + 1 : ℕ))

/-- When the last sublevel contains `x`, its new summand exactly compensates the
decrease of the constant. Outside it the new constant suffices on its own. -/
private lemma pointwise (r : X → ℝ) (x : X) (hx : 0 ≤ r x) (n : ℕ) :
    profile (r x) ≤ profile n + ∑ i ∈ range n, layer r i x := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, add_zero, Nat.cast_zero]
    exact profile_le le_rfl hx
  | succ n ih =>
    by_cases h : r x ≤ (n + 1 : ℕ)
    · have hlast : layer r n x = profile n - profile (n + 1 : ℕ) :=
        Set.indicator_of_mem (show x ∈ {y | r y ≤ (n + 1 : ℕ)} from h) _
      rw [sum_range_succ, hlast]
      linarith
    · refine (profile_le (by positivity) (lt_of_not_ge h).le).trans ?_
      apply le_add_of_nonneg_right
      exact sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => drop_nonneg i) _

/-- Summation by parts retaining the endpoint term. -/
private lemma sum_drops (n : ℕ) :
    (∑ i ∈ range n, (i + 1 : ℕ) * (profile i - profile (i + 1 : ℕ))) =
      (∑ i ∈ range n, profile i) - n * profile n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma tail_step (t : ℝ) (ht : 4 ≤ t) :
    profile t + 4 / t ≤ 4 / (t - 1) := by
  have ht₀ : 0 < t := by linarith
  have ht₁ : 0 < t - 1 := by linarith
  unfold profile
  field_simp
  linarith

/-- The first four weights cost at most 8/3. At each subsequent step the
remaining allowance decreases by at least the new weight. -/
private lemma sum_profile (n : ℕ) (hn : 4 ≤ n) :
    (∑ i ∈ range n, profile i) + 4 / ((n : ℝ) - 1) ≤ 4 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sum_range_succ, profile]
  | succ n hn ih =>
    rw [sum_range_succ, Nat.cast_succ, add_sub_cancel_right]
    linarith [tail_step n (by exact_mod_cast hn)]

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private lemma profile_integrable {r : X → ℝ} (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x) :
    Integrable (fun x => profile (r x)) μ := by
  refine (integrable_const (profile 0)).mono' ?_ (ae_of_all _ fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold profile
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (profile_nonneg _)]
    exact profile_le le_rfl (hr₀ x)

private lemma profile_integral {r : X → ℝ} (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    {B : ℝ} (hB : 0 < B) (hsub : ∀ h : ℝ, 0 < h → μ.real {x | r x ≤ h} ≤ B * h) :
    (∫ x, profile (r x) ∂μ) ≤ B * 4 := by
  let M := μ.real Set.univ
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (M / B))
  have hn₄ : (4 : ℝ) ≤ n := (le_max_left _ _).trans hn.le
  have hM : M ≤ B * n := by
    rw [mul_comm, ← div_le_iff₀ hB]
    exact (le_max_right _ _).trans hn.le
  have hset (i : ℕ) : MeasurableSet {x | r x ≤ (i + 1 : ℕ)} :=
    measurableSet_le hr measurable_const
  have hL (i : ℕ) : Integrable (layer r i) μ :=
    (integrable_const _).indicator (hset i)
  have hI (i : ℕ) :
      (∫ x, layer r i x ∂μ) ≤ B * ((i + 1 : ℕ) * (profile i - profile (i + 1 : ℕ))) := by
    unfold layer
    rw [integral_indicator_const _ (hset i), smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsub _ (by positivity)) (drop_nonneg i)
  have hsum : Integrable (fun x => ∑ i ∈ range n, layer r i x) μ :=
    integrable_finsetSum _ (fun i _ => hL i)
  calc
    _ ≤ ∫ x, profile n + ∑ i ∈ range n, layer r i x ∂μ :=
      integral_mono (profile_integrable hr hr₀) ((integrable_const _).add hsum)
        (fun x => pointwise r x (hr₀ x) n)
    _ = M * profile n + ∑ i ∈ range n, ∫ x, layer r i x ∂μ := by
      rw [integral_add (integrable_const _) hsum, integral_const, smul_eq_mul,
        integral_finsetSum _ (fun i _ => hL i)]
    _ ≤ M * profile n + ∑ i ∈ range n,
        B * ((i + 1 : ℕ) * (profile i - profile (i + 1 : ℕ))) :=
      add_le_add le_rfl (sum_le_sum fun i _ => hI i)
    _ = B * (∑ i ∈ range n, profile i) + (M - B * n) * profile n := by
      rw [← Finset.mul_sum, sum_drops]
      ring
    _ ≤ B * (∑ i ∈ range n, profile i) :=
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM)
        (profile_nonneg _))
    _ ≤ B * 4 := by
      have htail : 0 ≤ 4 / ((n : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right htail).trans
        (sum_profile n (by exact_mod_cast hn₄))) hB.le

end Sublevel

open Sublevel

/-- Lemma 101.11 (`st:dispersive:layer-cake`). A linear bound on the real masses
of the positive-width sublevels gives the kernel bound with constant two. -/
theorem dispersive_layer_cake [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → ℝ} (hG : Measurable G) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hsub : ∀ h : ℝ, 0 < h → μ.real {x | |G x| ≤ h} ≤ C * h / R)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    (∫ x, 1 / (1 + Λ ^ 2 * G x ^ 2) ∂μ) ≤ 2 * C / (Λ * R) := by
  let r := fun x => 2 * Λ * |G x|
  let B := C / (2 * Λ * R)
  have hr : Measurable r := measurable_const.mul (continuous_abs.measurable.comp hG)
  have hr₀ (x : X) : 0 ≤ r x := by unfold r; positivity
  have hB : 0 < B := by unfold B; positivity
  have hscaled (h : ℝ) (hh : 0 < h) : μ.real {x | r x ≤ h} ≤ B * h := by
    have hset : {x | r x ≤ h} = {x | |G x| ≤ h / (2 * Λ)} := by
      ext x
      simp only [Set.mem_setOf, r, le_div_iff₀ (by positivity : 0 < 2 * Λ), mul_comm |G x|]
    rw [hset]
    refine (hsub _ (by positivity)).trans_eq ?_
    unfold B
    ring
  have hkernel (x : X) : 1 / (1 + Λ ^ 2 * G x ^ 2) = profile (r x) := by
    unfold profile r
    rw [mul_pow, sq_abs]
    field_simp
    ring
  simp_rw [hkernel]
  refine (profile_integral hr hr₀ hB hscaled).trans_eq ?_
  unfold B
  ring

end Curvature
