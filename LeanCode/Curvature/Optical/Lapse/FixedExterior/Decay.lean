import Curvature.Optical.Lapse.FixedExterior.Words
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Four integrations in one coordinate

`st:foundation-caps:coordinate-decay`. The reciprocal `q` of `i∂Ψ` satisfies
`q ∂e^{iΨ} = e^{iΨ}`. Each integration by parts replaces the amplitude `b` by `-∂(qb)`,
keeps its support and costs one factor `d⁻¹`. The norms are compared pointwise,
so only the integrability of the derivatives of the first amplitude is used.
-/

open Finset MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U S : Set V} {e x : V}
    {n N : ℕ} {q b : V → ℂ} {Ψ : V → ℝ} {Q : ℝ}

/-- The sum of the derivatives through order `n` in one direction. -/
def jet (e : V) (n : ℕ) (b : V → ℂ) (x : V) : ℝ :=
  ∑ j ∈ range (n+1), ‖directional (List.replicate j e) b x‖

/-- The amplitude after one integration by parts. -/
def push (e : V) (q b : V → ℂ) (x : V) : ℂ := -fderiv ℝ (fun y => q y * b y) x e

theorem push_word (j : ℕ) : directional (List.replicate j e) (push e q b) =
    fun x => -directional (List.replicate (j+1) e) (fun y => q y * b y) x := by
  have h := words_neg (List.replicate j e) (directional [e] fun y => q y * b y)
  rw [replicate_step] at h
  exact h

theorem push_smooth (hU : IsOpen U) (hq : ContDiffOn ℝ (n+1:ℕ) q U)
    (hb : ContDiffOn ℝ (n+1:ℕ) b U) : ContDiffOn ℝ n (push e q b) U :=
  (directional_contDiffOn (vs := [e]) (k := n) hU (hq.mul hb) le_rfl).neg

theorem push_zero (hS : IsClosed S) (hb : ∀ x ∉ S, b x = 0) : ∀ x ∉ S, push e q b x = 0 := by
  intro x hx
  have h : (fun y => q y * b y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    rw [hb y hy, mul_zero]
  rw [push, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h, fderiv_fun_const]
  simp

theorem jet_nonneg : 0 ≤ jet e n b x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem jet_push (hU : IsOpen U) (hq : ContDiffOn ℝ (n+1:ℕ) q U)
    (hb : ContDiffOn ℝ (n+1:ℕ) b U) (hQ₀ : 0 ≤ Q)
    (hQ : ∀ j ≤ n+1, ∀ x ∈ U, ‖directional (List.replicate j e) q x‖ ≤ Q) (hx : x ∈ U) :
    jet e n (push e q b) x ≤ (n+1:ℕ) * 2^(n+1) * Q * jet e (n+1) b x := by
  have h (j : ℕ) (hj : j ∈ range (n+1)) : ‖directional (List.replicate j e) (push e q b) x‖ ≤
      2^(n+1) * Q * jet e (n+1) b x := by
    have hj' := Finset.mem_range.mp hj
    rw [push_word, norm_neg]
    refine (product_norm hU hq hb (show j+1 ≤ n+1 by omega) hx).trans ?_
    have h1 (p : ℕ × ℕ) (hp : p ∈ antidiagonal (j+1)) :
        ((j+1).choose p.1 : ℝ) * (‖directional (List.replicate p.1 e) q x‖ *
          ‖directional (List.replicate p.2 e) b x‖) ≤
        ((j+1).choose p.1 : ℝ) * (Q * jet e (n+1) b x) := by
      have hp' := Finset.mem_antidiagonal.mp hp
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hQ _ (by omega) x hx) ?_ (norm_nonneg _) hQ₀)
        (Nat.cast_nonneg _)
      exact Finset.single_le_sum (f := fun i => ‖directional (List.replicate i e) b x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, choose_sum, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hQ₀) jet_nonneg
    exact pow_le_pow_right₀ one_le_two (by omega)
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

section Integral
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem phase_integrable (hU : IsOpen U) (hΨ : ContinuousOn Ψ U) (hb : IntegrableOn b U μ) :
    IntegrableOn (fun x => Complex.exp (Complex.I * Ψ x) * b x) U μ := by
  have hc : ContinuousOn (fun x => Complex.exp (Complex.I * Ψ x)) U :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΨ)).cexp
  refine Integrable.mono hb ((hc.aestronglyMeasurable hU.measurableSet).mul hb.1)
    (.of_forall fun x => le_of_eq ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

variable [μ.IsAddHaarMeasure]

/-- One integration by parts. The amplitude vanishes off a closed subset of the open domain. -/
theorem push_integral (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U)
    (hΨ : ContDiffOn ℝ 1 Ψ U) (hq : ContDiffOn ℝ 1 q U) (hb : ContDiffOn ℝ 1 b U)
    (hi : ∀ x ∈ U, q x * (Complex.I * (fderiv ℝ Ψ x e : ℝ)) = 1)
    (hQ : ∀ x ∈ U, ‖q x‖ ≤ Q) (h₀ : ∀ x ∉ S, b x = 0) (hb₁ : IntegrableOn b U μ)
    (hb₂ : IntegrableOn (push e q b) U μ) :
    ∫ x, Complex.exp (Complex.I * Ψ x) * b x ∂μ =
      ∫ x, Complex.exp (Complex.I * Ψ x) * push e q b x ∂μ := by
  have hz (x : V) (hx : x ∉ U) : b x = 0 := h₀ x fun h => hx (hSU h)
  have full {f : V → ℂ} (hf : ∀ x ∉ U, f x = 0) (h : IntegrableOn f U μ) : Integrable f μ :=
    (integrableOn_iff_integrable_of_support_subset fun x hx =>
      by_contra fun hn => hx (hf x hn)).mp h
  have hd (x : V) (hx : x ∈ U) : HasFDerivAt (fun y => Complex.exp (Complex.I * Ψ y))
      (Complex.exp (Complex.I * Ψ x) • (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ Ψ x))) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x
      ((hΨ.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt).const_mul
        Complex.I).cexp
  have hg (x : V) : DifferentiableAt ℝ (fun y => q y * b y) x := by
    by_cases hx : x ∈ U
    · exact ((hq.mul hb).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    · refine (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hS.isOpen_compl.mem_nhds fun h => hx (hSU h)] with y hy
      rw [h₀ y hy, mul_zero]
  have hs : tsupport (fun y => q y * b y) ⊆ U := by
    refine (closure_minimal (fun x hx => by_contra fun hn => ?_) hS).trans hSU
    exact Function.mem_support.mp hx (by rw [h₀ x hn, mul_zero])
  have h1 (x : V) : fderiv ℝ (fun y => Complex.exp (Complex.I * Ψ y)) x e * (q x * b x) =
      Complex.exp (Complex.I * Ψ x) * b x := by
    by_cases hx : x ∈ U
    · rw [(hd x hx).fderiv]
      have := hi x hx
      change Complex.exp (Complex.I * Ψ x) * (Complex.I * (fderiv ℝ Ψ x e : ℝ)) * (q x * b x) = _
      linear_combination Complex.exp (Complex.I * Ψ x) * b x * this
    · rw [hz x hx, mul_zero, mul_zero, mul_zero]
  have h2 (x : V) : Complex.exp (Complex.I * Ψ x) * fderiv ℝ (fun y => q y * b y) x e =
      -(Complex.exp (Complex.I * Ψ x) * push e q b x) := by
    rw [push]; ring
  have hqb : IntegrableOn (fun x => q x * b x) U μ := by
    refine (hb₁.norm.const_mul Q).mono ((hq.continuousOn.mul hb.continuousOn).aestronglyMeasurable
      hU.measurableSet) ((ae_restrict_iff' hU.measurableSet).mpr (.of_forall fun x hx => ?_))
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hQ x hx) (norm_nonneg _)).trans (le_abs_self _)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℂ) (v := e)
    (f := fun y => Complex.exp (Complex.I * Ψ y)) (g := fun y => q y * b y)
    (by simp_rw [h1]
        exact full (fun x hx => by rw [hz x hx, mul_zero])
          (phase_integrable hU hΨ.continuousOn hb₁))
    (by simp_rw [h2]
        exact (full (fun x hx => by rw [push_zero hS h₀ x fun h => hx (hSU h), mul_zero])
          (phase_integrable hU hΨ.continuousOn hb₂)).neg)
    (full (fun x hx => by rw [hz x hx, mul_zero, mul_zero])
      (phase_integrable hU hΨ.continuousOn hqb))
    (fun x hx => (hd x (hs hx)).differentiableAt) (fun x _ => hg x)
  simp_rw [h1, h2, integral_neg] at key
  exact (neg_injective key).symm

/-- Repeated integration by parts with a bounded reciprocal. -/
theorem integral_decay (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U)
    (hΨ : ContDiffOn ℝ 1 Ψ U) (hq : ContDiffOn ℝ N q U)
    (hi : ∀ x ∈ U, q x * (Complex.I * (fderiv ℝ Ψ x e : ℝ)) = 1) (hQ₀ : 0 ≤ Q)
    (hQ : ∀ j ≤ N, ∀ x ∈ U, ‖directional (List.replicate j e) q x‖ ≤ Q) :
    ∀ n ≤ N, ∀ b : V → ℂ, ContDiffOn ℝ n b U → (∀ x ∉ S, b x = 0) →
      (∀ j ≤ n, IntegrableOn (directional (List.replicate j e) b) U μ) →
      ‖∫ x, Complex.exp (Complex.I * Ψ x) * b x ∂μ‖ ≤
        (N * 2^N * Q)^n * ∫ x in U, jet e n b x ∂μ := by
  intro n
  induction n with
  | zero =>
    intro _ b _ h₀ _
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [pow_zero, one_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      fun x hx => by rw [h₀ x fun h => hx (hSU h), mul_zero, norm_zero]]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ‖Complex.exp (Complex.I * Ψ x) * b x‖ = jet e 0 b x
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, jet,
      Finset.sum_range_one]
    rfl
  | succ n ih =>
    intro hn b hb h₀ hint
    have hq' : ContDiffOn ℝ (n+1:ℕ) q U := hq.of_le (by exact_mod_cast hn)
    have h1 : (1 : ℕ∞ω) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hs := push_smooth (e := e) hU hq' hb
    have hj : IntegrableOn (jet e (n+1) b) U μ :=
      integrable_finsetSum _ fun j hj => (hint j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).norm
    have hb' (x : V) (hx : x ∈ U) := jet_push hU hq' hb hQ₀
      (fun j hj => hQ j (hj.trans hn)) hx
    have hp (j : ℕ) (hj' : j ≤ n) :
        IntegrableOn (directional (List.replicate j e) (push e q b)) U μ := by
      have hc : ContinuousOn (directional (List.replicate j e) (push e q b)) U :=
        (directional_contDiffOn (k := 0) hU hs (by simpa using hj')).continuousOn
      refine (hj.const_mul ((n+1:ℕ) * 2^(n+1) * Q)).mono (hc.aestronglyMeasurable hU.measurableSet)
        ((ae_restrict_iff' hU.measurableSet).mpr (.of_forall fun x hx => ?_))
      refine le_trans ?_ ((hb' x hx).trans (le_abs_self _))
      exact Finset.single_le_sum
        (f := fun i => ‖directional (List.replicate i e) (push e q b) x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))
    rw [push_integral hU hS hSU hΨ (hq'.of_le h1) (hb.of_le h1) hi (hQ 0 (Nat.zero_le N)) h₀
      (hint 0 (Nat.zero_le _)) (hp 0 (Nat.zero_le _))]
    refine (ih (Nat.le_of_succ_le hn) _ hs (push_zero hS h₀) hp).trans ?_
    have h2 : ∫ x in U, jet e n (push e q b) x ∂μ ≤
        N * 2^N * Q * ∫ x in U, jet e (n+1) b x ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrable_finsetSum _ fun j hj =>
        (hp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).norm) (hj.const_mul _)
        hU.measurableSet fun x hx => (hb' x hx).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hQ₀) jet_nonneg
      exact mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ one_le_two hn) (by positivity)
        (Nat.cast_nonneg _)
    calc _ ≤ (N * 2^N * Q)^n * (N * 2^N * Q * ∫ x in U, jet e (n+1) b x ∂μ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

end Integral

/-- The absolute constant of the decay estimate. -/
def decayConstant : ℝ := (4 * 2^4 * 128^5)^4

/-- `st:foundation-caps:coordinate-decay`. Four integrations by parts in one coordinate.
The phase and the amplitude need only five and four derivatives, and `d` is any positive number. -/
theorem coordinate_decay (i : Fin 3) {d : ℝ} {O : Set (Domain 3)} {Ψ : Domain 3 → ℝ}
    {B : Domain 3 → ℂ} (hd : 0 < d) (hO : IsOpen O) (hΨ : ContDiffOn ℝ 5 Ψ O)
    (hl : ∀ x ∈ O, d/4 ≤ |fderiv ℝ Ψ x (axis i)|)
    (hu : ∀ j, 1 ≤ j → j ≤ 5 → ∀ x ∈ O,
      |directional (List.replicate j (axis i)) Ψ x| ≤ 2*d)
    (hB : ContDiffOn ℝ 4 B O) (hs : closure {x ∈ O | B x ≠ 0} ⊆ O)
    (hi : ∀ j ≤ 4, IntegrableOn (directional (List.replicate j (axis i)) B) O) :
    ‖∫ x in O, Complex.exp (Complex.I * Ψ x) * B x‖ ≤ decayConstant * (d^4)⁻¹ *
      ∑ j ∈ range 5, ∫ x in O, ‖directional (List.replicate j (axis i)) B x‖ := by
  let e : Domain 3 := axis i
  let T : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hT (t : ℝ) : ‖T t‖ = |t| := by simp [T]
  let z (x : Domain 3) : ℂ := T (directional [e] Ψ x)
  have h1 : ContDiffOn ℝ (4:ℕ) (directional [e] Ψ) O :=
    directional_contDiffOn (vs := [e]) (k := 4) (j := 5) hO (by exact_mod_cast hΨ) le_rfl
  have hz : ContDiffOn ℝ (4:ℕ) z O := T.contDiff.comp_contDiffOn h1
  have hzj (j : ℕ) (hj : j ≤ 4) (x : Domain 3) (hx : x ∈ O) :
      ‖directional (List.replicate j e) z x‖ = |directional (List.replicate (j+1) e) Ψ x| := by
    rw [words_map hO h1 T (by simpa using hj) hx, hT, replicate_step]
  have hr := reciprocal_bound (e := e) (z := z) (L := d) (A := 2) (c := 1/4) (W := 128) (n := 4)
    hO hz hd (by norm_num) (fun x hx => by
      have := hzj 0 (Nat.zero_le _) x hx
      change ‖z x‖ = |fderiv ℝ Ψ x e| at this
      rw [this]
      linarith [hl x hx])
    (fun j h h' x hx => by rw [hzj j h' x hx]; exact hu (j+1) (by omega) (by omega) x hx)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn (x : Domain 3) (hx : x ∈ O) : z x ≠ 0 := by
    have := hzj 0 (Nat.zero_le _) x hx
    change ‖z x‖ = |fderiv ℝ Ψ x e| at this
    rw [← norm_pos_iff, this]
    linarith [hl x hx]
  let S := closure {x ∈ O | B x ≠ 0}
  let b := O.indicator B
  have hb : EqOn b B O := fun x hx => indicator_of_mem hx B
  have hw (j : ℕ) := words_congr hO hb (List.replicate j e)
  have hm := hO.measurableSet
  have h2 := integral_decay (μ := volume) (e := e) (S := S) (N := 4)
    (q := fun x => (z x)⁻¹) (Q := 128^5/d) hO isClosed_closure hs (hΨ.of_le (by norm_num))
    (hz.inv hn) (fun x hx => inv_mul_cancel₀ (hn x hx)) (by positivity)
    (fun j hj x hx => (hr j hj x hx).trans (by
      gcongr
      · norm_num
      · omega))
    4 le_rfl b (hB.congr hb) (fun x hx => by
      by_contra h
      refine hx (subset_closure ?_)
      by_cases hO' : x ∈ O
      · exact ⟨hO', by rwa [hb hO'] at h⟩
      · exact absurd (indicator_of_notMem hO' B) h)
    (fun j hj => (integrableOn_congr_fun (hw j) hm).mpr (hi j hj))
  have h3 : ∫ x, Complex.exp (Complex.I * Ψ x) * b x =
      ∫ x in O, Complex.exp (Complex.I * Ψ x) * B x := by
    rw [← integral_indicator hm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ O
    · simp [b, hx]
    · simp [b, hx]
  have h4 : ∫ x in O, jet e 4 b x =
      ∑ j ∈ range 5, ∫ x in O, ‖directional (List.replicate j e) B x‖ := by
    rw [← integral_finsetSum _ fun j hj => (hi j (by have := Finset.mem_range.mp hj; omega)).norm]
    refine setIntegral_congr_fun hm fun x hx => ?_
    exact Finset.sum_congr rfl fun j _ => congrArg norm (hw j hx)
  rw [h3, h4] at h2
  refine h2.trans (le_of_eq ?_)
  rw [decayConstant]
  push_cast
  field_simp
  rfl

end Curvature.Optical.Lapse.FixedExterior
