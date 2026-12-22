import Curvature.Analysis.MatrixEstimates

/-!
# Gram matrices close to the identity

The linear algebra in Lemmas `st:dispersive:chart` and `st:fd119-1:slice-metric`.
The rows b⁻¹N and −b⁻²dᵢN + b⁻¹Wᵢ with N a unit vector orthogonal to W₁, W₂ have the
block Gram matrix of the text, and its distance from the identity is bounded entry by
entry. For a map A with adjoint S and AS within δ < 1 of the identity, Cauchy–Schwarz
gives the forward and inverse bounds of A and the defect of the transported metric.
-/

open Module
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive.GramMatrix

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {B : LinearMap.BilinForm ℝ X}

section Entries

/-- The rows of the differential of the optical map. -/
def rows (b : ℝ) (d : Fin 2 → ℝ) (N : X) (W : Fin 2 → X) : Fin 3 → X :=
  Fin.cons (b⁻¹ • N) fun i => -(b⁻¹^2 * d i) • N + b⁻¹ • W i

/-- The matrix of pairings of three vectors. -/
def gram (B : LinearMap.BilinForm ℝ X) (r : Fin 3 → X) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i k => B (r i) (r k)

variable {b : ℝ} {d : Fin 2 → ℝ} {N : X} {W : Fin 2 → X}

theorem block (hs : ∀ x y, B x y = B y x) (hN : B N N = 1) (hW : ∀ i, B N (W i) = 0) :
    gram B (rows b d N W) 0 0 = b⁻¹^2 ∧
    (∀ i, gram B (rows b d N W) 0 i.succ = -(b⁻¹^3 * d i)) ∧
    (∀ i, gram B (rows b d N W) i.succ 0 = -(b⁻¹^3 * d i)) ∧
    ∀ i k, gram B (rows b d N W) i.succ k.succ =
      b⁻¹^2 * B (W i) (W k) + b⁻¹^4 * (d i * d k) := by
  have hW' i : B (W i) N = 0 := (hs _ _).trans (hW i)
  refine ⟨?_,fun i => ?_,fun i => ?_,fun i k => ?_⟩ <;>
  · simp only [gram,rows,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hN,hW,hW']
    ring

private theorem inverse_bounds {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1/20) (hb : |b-1| ≤ ε) :
    0 < b⁻¹ ∧ |b⁻¹^2 - 1| ≤ 23/10*ε ∧ b⁻¹^2 ≤ 1109/1000 ∧ b⁻¹^3 ≤ 12/10 := by
  have hb' := abs_le.mp hb
  have hp : 0 < b := by linarith
  have hi : b⁻¹ ≤ 20/19 := by
    rw [inv_le_comm₀ hp (by norm_num)]
    linarith
  have hq : 0 < b⁻¹ := inv_pos.mpr hp
  have h₂ : b⁻¹^2 ≤ (20/19)^2 := pow_le_pow_left₀ hq.le hi 2
  have h₃ : b⁻¹^3 ≤ (20/19)^3 := pow_le_pow_left₀ hq.le hi 3
  refine ⟨hq,?_,h₂.trans (by norm_num),h₃.trans (by norm_num)⟩
  have he : b⁻¹^2 - 1 = -((b-1) * (b+1) * b⁻¹^2) := by
    field_simp
    ring
  rw [he,abs_neg,abs_mul,abs_mul,abs_of_pos (pow_pos hq 2),abs_of_pos (by linarith : 0 < b+1)]
  calc |b-1| * (b+1) * b⁻¹^2 ≤ ε * (41/20) * (20/19)^2 := by gcongr; linarith
    _ ≤ 23/10*ε := by linarith

/-- The distance of the block matrix from the identity. -/
theorem near_one (hs : ∀ x y, B x y = B y x) (hN : B N N = 1) (hW : ∀ i, B N (W i) = 0)
    {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1/20) (hb : |b-1| ≤ ε) (hd : ∀ i, |d i| ≤ ε)
    (hG : ∀ i k, |B (W i) (W k) - if i = k then 1 else 0| ≤ ε) :
    ‖euclideanOperator (gram B (rows b d N W) - 1)‖ ≤ 10*ε := by
  obtain ⟨hq,h₁,h₂,h₃⟩ := inverse_bounds h0 hε hb
  obtain ⟨g₀,g₁,g₂,g₃⟩ := block (b := b) (d := d) hs hN hW
  set 𝒢 := gram B (rows b d N W)
  have e₀ : |(𝒢 - 1) 0 0| ≤ 23/10*ε := by
    rw [Matrix.sub_apply,g₀,Matrix.one_apply_eq]
    exact h₁
  have hr (i : Fin 2) : |b⁻¹^3 * d i| ≤ 12/10*ε := by
    rw [abs_mul,abs_of_pos (pow_pos hq 3)]
    exact mul_le_mul h₃ (hd i) (abs_nonneg _) (by norm_num)
  have e₁ (i : Fin 2) : |(𝒢 - 1) 0 i.succ| ≤ 12/10*ε := by
    rw [Matrix.sub_apply,g₁,Matrix.one_apply_ne (Fin.succ_ne_zero i).symm,sub_zero,abs_neg]
    exact hr i
  have e₂ (i : Fin 2) : |(𝒢 - 1) i.succ 0| ≤ 12/10*ε := by
    rw [Matrix.sub_apply,g₂,Matrix.one_apply_ne (Fin.succ_ne_zero i),sub_zero,abs_neg]
    exact hr i
  have e₃ (i k : Fin 2) : |(𝒢 - 1) i.succ k.succ| ≤ 35/10*ε := by
    have ho : (1 : Matrix (Fin 3) (Fin 3) ℝ) i.succ k.succ = if i = k then 1 else 0 := by
      simp only [Matrix.one_apply,Fin.succ_inj]
    rw [Matrix.sub_apply,g₃,ho]
    have hk := hG i k
    set δ : ℝ := if i = k then 1 else 0
    have hδ : |δ| ≤ 1 := by
      dsimp only [δ]
      split_ifs <;> norm_num
    have hu : |B (W i) (W k)| ≤ 21/20 := by
      calc |B (W i) (W k)| = |(B (W i) (W k) - δ) + δ| := by rw [sub_add_cancel]
        _ ≤ ε + 1 := (abs_add_le _ _).trans (add_le_add hk hδ)
        _ ≤ 21/20 := by linarith
    have hf : b⁻¹^4 ≤ 1109/1000 * (1109/1000) := by
      rw [show b⁻¹^4 = b⁻¹^2 * b⁻¹^2 by ring]
      exact mul_le_mul h₂ h₂ (by positivity) (by norm_num)
    have hdd : |b⁻¹^4 * (d i * d k)| ≤ 1109/1000 * (1109/1000) * (ε * ε) := by
      rw [abs_mul,abs_mul,abs_of_pos (pow_pos hq 4)]
      exact mul_le_mul hf (mul_le_mul (hd i) (hd k) (abs_nonneg _) h0) (by positivity)
        (by norm_num)
    have he : b⁻¹^2 * B (W i) (W k) + b⁻¹^4 * (d i * d k) - δ =
        (b⁻¹^2 - 1) * B (W i) (W k) + (B (W i) (W k) - δ) + b⁻¹^4 * (d i * d k) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ hk)) hdd).trans (?_ : 23/10*ε*(21/20) + ε + _ ≤ _))
    · rw [abs_mul]
      exact mul_le_mul h₁ hu (abs_nonneg _) (by positivity)
    · nlinarith
  refine (opNorm_le_frobenius _).trans (le_of_sq_le_sq ?_ (by positivity))
  have sq {a c : ℝ} (h : |a| ≤ c) : a^2 ≤ c^2 := sq_le_sq.mpr (h.trans (le_abs_self c))
  rw [frobenius_norm_sq,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 2),Fin.sum_univ_two]
  nlinarith [sq e₀,sq (e₁ 0),sq (e₁ 1),sq (e₂ 0),sq (e₂ 1),sq (e₃ 0 0),sq (e₃ 0 1),sq (e₃ 1 0),
    sq (e₃ 1 1),sq_nonneg ε]

end Entries

section Adjoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : X →ₗ[ℝ] F} {S : F →ₗ[ℝ] X} {δ : ℝ}

/-- The forward bound. -/
theorem forward (hs : ∀ x y, B x y = B y x) (h0 : ∀ x, 0 ≤ B x x) (hδ : 0 ≤ δ)
    (hS : ∀ y x, B (S y) x = ⟪y,A x⟫) (hG : ∀ y, ‖A (S y) - y‖ ≤ δ * ‖y‖) (x : X) :
    ‖A x‖^2 ≤ (1+δ) * B x x := by
  obtain hz | hz := (sq_nonneg ‖A x‖).eq_or_lt
  · rw [← hz]
    exact mul_nonneg (by linarith) (h0 x)
  have hc := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le B h0 (S (A x)) x
  rw [hs x,hS,real_inner_self_eq_norm_sq] at hc
  have hu : B (S (A x)) (S (A x)) ≤ (1+δ) * ‖A x‖^2 := by
    rw [hS]
    have hd : ⟪A x,A (S (A x))⟫ = ‖A x‖^2 + ⟪A x,A (S (A x)) - A x⟫ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
      ring
    rw [hd]
    have hn := (real_inner_le_norm (A x) (A (S (A x)) - A x)).trans
      (mul_le_mul_of_nonneg_left (hG (A x)) (norm_nonneg _))
    nlinarith
  have hx := hc.trans (mul_le_mul_of_nonneg_right hu (h0 x))
  refine le_of_mul_le_mul_left ?_ hz
  linarith

theorem expand (hδ : δ < 1) (hG : ∀ y, ‖A (S y) - y‖ ≤ δ * ‖y‖) (y : F) :
    ‖y‖ ≤ ‖A (S y)‖ / (1-δ) := by
  rw [le_div_iff₀ (by linarith)]
  have h₁ := norm_sub_norm_le y (A (S y))
  rw [norm_sub_rev] at h₁
  linarith [h₁.trans (hG y)]

/-- Every source vector is the adjoint image of a target vector. -/
theorem surjective [FiniteDimensional ℝ F] (hA : Function.Injective A) (hδ : δ < 1)
    (hG : ∀ y, ‖A (S y) - y‖ ≤ δ * ‖y‖) : Function.Surjective S := by
  have hi : Function.Injective (A ∘ₗ S) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    have he := expand hδ hG y
    change A (S y) = 0 at hy
    rw [hy,norm_zero,zero_div] at he
    exact norm_le_zero_iff.mp he
  intro x
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi (A x)
  exact ⟨y,hA hy⟩

variable [FiniteDimensional ℝ F] (hA : Function.Injective A) (hδ : δ < 1)
    (hS : ∀ y x, B (S y) x = ⟪y,A x⟫) (hG : ∀ y, ‖A (S y) - y‖ ≤ δ * ‖y‖)
include hA hδ hS hG

/-- The bound for the inverse of A. -/
theorem backward (x : X) : B x x ≤ ‖A x‖^2 / (1-δ) := by
  obtain ⟨y,rfl⟩ := surjective hA hδ hG x
  rw [hS]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (expand hδ hG y)
    (norm_nonneg _)).trans_eq ?_)
  ring

/-- The defect of the metric transported by A from the Euclidean metric. -/
theorem defect (h0 : 0 ≤ δ) (x x' : X) :
    |B x x' - ⟪A x,A x'⟫| ≤ δ / (1-δ) * ‖A x‖ * ‖A x'‖ := by
  obtain ⟨y,rfl⟩ := surjective hA hδ hG x
  rw [hS,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_sub_rev]
  refine (hG y).trans ((mul_le_mul_of_nonneg_left (expand hδ hG y) h0).trans_eq ?_)
  ring

end Adjoint

end Curvature.Dispersive.GramMatrix
