import Curvature.Optical.Lapse.FixedExterior.Products

/-!
# Words of derivatives in one direction

Auxiliary rules for `st:foundation-caps:coordinate-decay` and
`st:x3-133:spatial-exterior`. The reciprocal of a function with a lower bound
inherits the bounds of its directional derivatives. This follows from the Leibniz
rule for the product with the function itself, which is one.
-/

open Finset Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev

section General
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {f g : V → E} {k : ℕ}

theorem words_append (vs ws : List V) (f : V → E) :
    directional (vs ++ ws) f = directional vs (directional ws f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append, directional, ih, directional]

theorem words_congr (hU : IsOpen U) (h : EqOn f g U) (vs : List V) :
    EqOn (directional vs f) (directional vs g) U := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    intro x hx
    change fderiv ℝ (directional vs f) x v = fderiv ℝ (directional vs g) x v
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (ih.eventuallyEq_of_mem (hU.mem_nhds hx))]

theorem words_neg (vs : List V) (f : V → E) :
    directional vs (fun x => -f x) = fun x => -directional vs f x := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    change fderiv ℝ (directional vs fun x => -f x) x v = -fderiv ℝ (directional vs f) x v
    rw [ih, fderiv_fun_neg]
    rfl

theorem words_zero (vs : List V) : directional vs (fun _ : V => (0:E)) = fun _ => 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    rw [directional, ih, fderiv_fun_const]
    rfl

theorem words_const {vs : List V} (h : vs ≠ []) (c : E) :
    directional vs (fun _ : V => c) = fun _ => 0 := by
  induction vs with
  | nil => exact absurd rfl h
  | cons v vs ih =>
    funext x
    rcases eq_or_ne vs [] with rfl | hv
    · simp [directional]
    · rw [directional, ih hv, fderiv_fun_const]
      rfl

theorem words_map (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (T : E →L[ℝ] F) {vs : List V}
    (h : vs.length ≤ k) :
    EqOn (directional vs fun x => T (f x)) (fun x => T (directional vs f x)) U := by
  induction vs with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    intro x hx
    have hs : DifferentiableAt ℝ (directional vs f) x :=
      ((directional_contDiffOn (k := 1) hU hf (by simp only [List.length_cons] at h; omega)
        ).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (directional vs fun x => T (f x)) x v = T (fderiv ℝ (directional vs f) x v)
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      ((ih (Nat.le_of_succ_le h)).eventuallyEq_of_mem (hU.mem_nhds hx))]
    exact DFunLike.congr_fun (T.hasFDerivAt.comp x hs.hasFDerivAt).fderiv v

/-- A linear function of a pair may be differentiated in both components. -/
theorem words_pair {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : V → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) (T : E × F →L[ℝ] G)
    {vs : List V} (h : vs.length ≤ k) :
    EqOn (directional vs fun x => T (f x,g x))
      (fun x => T (directional vs f x,directional vs g x)) U := by
  intro x hx
  have hp := hf.prodMk hg
  have h1 := words_map hU hp (ContinuousLinearMap.fst ℝ E F) h hx
  have h2 := words_map hU hp (ContinuousLinearMap.snd ℝ E F) h hx
  have h3 := words_map hU hp T h hx
  dsimp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd'] at h1 h2 h3 ⊢
  rw [h3,h1,h2]

theorem replicate_step (e : V) (j : ℕ) (f : V → E) :
    directional (List.replicate j e) (directional [e] f) =
      directional (List.replicate (j+1) e) f := by
  rw [← words_append, List.replicate_succ']

end General

section Reciprocal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {e : V}
    {n j : ℕ} {f g z : V → ℂ} {x : V}

/-- The norm form of the Leibniz rule in one direction. -/
theorem product_norm (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U)
    (hj : j ≤ n) (hx : x ∈ U) :
    ‖directional (List.replicate j e) (fun y => f y * g y) x‖ ≤
      ∑ p ∈ antidiagonal j, (j.choose p.1 : ℝ) *
        (‖directional (List.replicate p.1 e) f x‖ * ‖directional (List.replicate p.2 e) g x‖) := by
  rw [replicate_mul e hU hf hg hj hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]

theorem choose_sum (m : ℕ) : ∑ p ∈ antidiagonal m, (m.choose p.1 : ℝ) = 2^m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => (m.choose a : ℝ))]
  exact_mod_cast Nat.sum_range_choose m

/-- Bounds of the derivatives of a reciprocal in one direction. -/
theorem reciprocal_bound {L A c W : ℝ} (hU : IsOpen U) (hz : ContDiffOn ℝ n z U)
    (hL : 0 < L) (hc : 0 < c) (hl : ∀ x ∈ U, c * L ≤ ‖z x‖)
    (hA : ∀ j, 1 ≤ j → j ≤ n → ∀ x ∈ U, ‖directional (List.replicate j e) z x‖ ≤ A * L)
    (hA₀ : 0 ≤ A) (hW : 1 ≤ W) (h₀ : 1 ≤ c * W) (h₁ : 2^n * A ≤ c * W) :
    ∀ j ≤ n, ∀ x ∈ U, ‖directional (List.replicate j e) (fun y => (z y)⁻¹) x‖ ≤ W^(j+1) / L := by
  have hn (x : V) (hx : x ∈ U) : z x ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hc hL).trans_le (hl x hx))
  have hi : ContDiffOn ℝ n (fun y => (z y)⁻¹) U := hz.inv hn
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj x hx
    have hp : 0 < c * L := mul_pos hc hL
    refine (le_div_iff₀ hL).mpr (le_of_mul_le_mul_left ?_ hc)
    rcases j with _ | m
    · change c * (‖(z x)⁻¹‖ * L) ≤ c * W^1
      rw [norm_inv, pow_one]
      have h : ‖z x‖⁻¹ * (c * L) ≤ 1 := by
        rw [inv_mul_le_iff₀ (hp.trans_le (hl x hx)), mul_one]
        exact hl x hx
      calc c * (‖z x‖⁻¹ * L) = ‖z x‖⁻¹ * (c * L) := by ring
        _ ≤ c * W := h.trans h₀
    · have h1 : EqOn (fun y => z y * (z y)⁻¹) (fun _ => (1:ℂ)) U :=
        fun y hy => mul_inv_cancel₀ (hn y hy)
      have h2 := words_congr hU h1 (List.replicate (m+1) e) hx
      rw [words_const (by simp), replicate_mul e hU hz hi hj hx] at h2
      dsimp only at h2
      rw [Finset.Nat.sum_antidiagonal_succ] at h2
      have h3 : z x * directional (List.replicate (m+1) e) (fun y => (z y)⁻¹) x =
          -∑ p ∈ antidiagonal m, ((m+1).choose (p.1+1) : ℂ) *
            (directional (List.replicate (p.1+1) e) z x *
              directional (List.replicate p.2 e) (fun y => (z y)⁻¹) x) := by
        rw [eq_neg_iff_add_eq_zero, ← h2]
        simp [directional]
      have h4 : c * L * ‖directional (List.replicate (m+1) e) (fun y => (z y)⁻¹) x‖ ≤
          ∑ p ∈ antidiagonal m, ((m+1).choose (p.1+1) : ℝ) * (A * W^(m+1)) := by
        refine (mul_le_mul_of_nonneg_right (hl x hx) (norm_nonneg _)).trans ?_
        rw [← norm_mul, h3, norm_neg]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hq := Finset.mem_antidiagonal.mp hp
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h5 := hA (p.1+1) (by omega) (by omega) x hx
        have h6 := ih p.2 (by omega) (by omega) x hx
        calc _ ≤ (A * L) * (W^(p.2+1) / L) :=
              mul_le_mul h5 h6 (norm_nonneg _) (mul_nonneg hA₀ hL.le)
          _ = A * W^(p.2+1) := by field_simp
          _ ≤ A * W^(m+1) := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hW (by omega)) hA₀
      have h7 : ∑ p ∈ antidiagonal m, ((m+1).choose (p.1+1) : ℝ) ≤ 2^n := by
        have h := choose_sum (m+1)
        rw [Finset.Nat.sum_antidiagonal_succ] at h
        have : (2:ℝ)^(m+1) ≤ 2^n := pow_le_pow_right₀ one_le_two hj
        simp only [Nat.choose_zero_right, Nat.cast_one] at h
        linarith
      calc c * (‖directional (List.replicate (m+1) e) (fun y => (z y)⁻¹) x‖ * L)
          = c * L * ‖directional (List.replicate (m+1) e) (fun y => (z y)⁻¹) x‖ := by ring
        _ ≤ (∑ p ∈ antidiagonal m, ((m+1).choose (p.1+1) : ℝ)) * (A * W^(m+1)) := by
            rwa [Finset.sum_mul]
        _ ≤ 2^n * (A * W^(m+1)) := mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = (2^n * A) * W^(m+1) := by ring
        _ ≤ (c * W) * W^(m+1) := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = c * W^(m+1+1) := by ring

end Reciprocal
end Curvature.Optical.Lapse.FixedExterior
