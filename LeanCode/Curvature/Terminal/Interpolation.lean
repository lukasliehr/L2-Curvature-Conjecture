import Curvature.Terminal.Interpolation.Products

/-!
# One scale for integer orders and products on balls

Lemma 127.4 (`st:terminal-all:interpolation`). The scale is an
intermediate value of `A R^{2m}`. All intermediate Sobolev orders lie on
the geometric scale by log convexity. Each input may have its own starting
order one or two, and the constant depends on `m` only.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Interpolation

open Harmonic (X)
open Sobolev (axis)
open Weighted (unweightedNorm vol)

/-- The scale. For `m = 0` and for equal ends it is one. -/
theorem scale (m : ℕ) {A Y : ℝ} (hA : 0 ≤ A) (h : A ≤ Y) (h₀ : A = 0 → Y = 0)
    (hm : m = 0 → Y = A) : ∃ R : ℝ, 1 ≤ R ∧ A * R ^ (2*m) = Y := by
  by_cases he : Y = A
  · exact ⟨1,le_rfl,by rw [one_pow,mul_one,he]⟩
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hz => he (hm hz)
  have hA' : 0 < A := hA.lt_of_ne fun hz => he (by rw [h₀ hz.symm,← hz])
  have hz : 1 ≤ Y / A := (one_le_div hA').mpr h
  have hc : ContinuousOn (fun R : ℝ => R ^ (2*m)) (Icc 1 (Y/A)) := (continuous_pow _).continuousOn
  have hmem : Y / A ∈ Icc ((1:ℝ) ^ (2*m)) ((Y/A) ^ (2*m)) :=
    ⟨by rwa [one_pow],le_self_pow₀ hz (by omega)⟩
  obtain ⟨R,hR,hv⟩ := intermediate_value_Icc hz hc hmem
  exact ⟨R,hR.1,by rw [show R ^ (2*m) = Y / A from hv,mul_div_cancel₀ _ hA'.ne']⟩

/-- The constant of the lemma. -/
def constant (m : ℕ) : ℝ := factorConstant m ^ (m+2)

theorem factorConstant_le (m : ℕ) : factorConstant m ≤ constant m :=
  le_self_pow₀ (factorConstant_ge m) (by omega)

theorem constant_ge (m : ℕ) : 1 ≤ constant m := (factorConstant_ge m).trans (factorConstant_le m)

section

variable {m : ℕ} {A R ρ : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hρ : 1 ≤ ρ)
include hA hR hρ

/-- The pointwise supremum bound at every point of the open ball. -/
theorem pointwise_le {b : ℕ} {v : X → ℝ} (h : Derivative m A R ρ b v) (hb : b < m) {x : X}
    (hx : x ∈ Weighted.ball ρ) : |v x| ≤ constant m * (A * R ^ (2*(b+1))) :=
  (h.sup_le hA hR hρ hb hx).trans (mul_le_mul_of_nonneg_right (factorConstant_le m)
    (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _)))

theorem orders {l i : ℕ} {u : X → ℝ} (h : Input m A R ρ l u) (hi : i ≤ m) :
    unweightedNorm (Weighted.ball ρ) (l+i) u ≤
      ENNReal.ofReal (constant m * (A * R ^ (2*i))) := by
  refine (ENNReal.le_ofReal_iff_toReal_le (h.smooth.finite _) ?_).mpr ?_
  · exact mul_nonneg (zero_le_one.trans (constant_ge m))
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _))
  · exact (h.order_le hA hR hρ hi).trans (mul_le_mul_of_nonneg_right
      ((orderConstant_le m).trans (factorConstant_le m))
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _)))

theorem derivatives {b : ℕ} {v : X → ℝ} (h : Derivative m A R ρ b v) :
    (b ≤ m + 1 → eLpNorm v 2 (vol (Weighted.ball ρ)) ≤
      ENNReal.ofReal (constant m * (A * R ^ (2*(b-1))))) ∧
    (b ≤ m → eLpNorm v 6 (vol (Weighted.ball ρ)) ≤
      ENNReal.ofReal (constant m * (A * R ^ (2*b)))) ∧
    (b < m → eLpNorm v ⊤ (vol (Weighted.ball ρ)) ≤
      ENNReal.ofReal (constant m * (A * R ^ (2*(b+1))))) := by
  have hY (i : ℕ) : 0 ≤ A * R ^ i := mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _)
  have hK (i : ℕ) : 0 ≤ constant m * (A * R ^ i) :=
    mul_nonneg (zero_le_one.trans (constant_ge m)) (hY i)
  have hl (i : ℕ) := mul_le_mul_of_nonneg_right (factorConstant_le m) (hY i)
  refine ⟨fun hb => ?_,fun hb => ?_,fun hb => ?_⟩
  · exact (ENNReal.le_ofReal_iff_toReal_le h.memLp_two.2.ne (hK _)).mpr
      ((h.two_le hA hR hρ hb).trans (hl _))
  · obtain ⟨h₁,h₂⟩ := h.six_le hA hR hρ hb
    exact (ENNReal.le_ofReal_iff_toReal_le h₁.2.ne (hK _)).mpr (h₂.trans (hl _))
  · rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem (Weighted.ball ρ).isOpen.measurableSet] with x hx
    exact pointwise_le hA hR hρ h hb hx

theorem products {j d : ℕ} (hj : j ≤ m) (hd : 2 ≤ d) {b : Fin d → ℕ} {v : Fin d → X → ℝ}
    (hv : ∀ i, Derivative m A R ρ (b i) (v i)) (hs : ∑ i, (b i + 1) = j + 2) :
    eLpNorm (fun x => ∏ i, v i x) 2 (vol (Weighted.ball ρ)) ≤
      ENNReal.ofReal (constant m * A ^ d * R ^ (2*j-1)) := by
  obtain ⟨hm,hb⟩ := product_le hA hR hρ hd hv hs hj
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hC : 0 ≤ constant m := zero_le_one.trans (constant_ge m)
  refine (ENNReal.le_ofReal_iff_toReal_le hm.2.ne (by positivity)).mpr (hb.trans ?_)
  have hcard : d ≤ j + 2 := by
    rw [← hs]
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun i : Fin d => b i + 1) 1
      (fun _ _ => by omega)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hA _))
    (pow_nonneg hR₀ _)
  exact pow_le_pow_right₀ (factorConstant_ge m) (by omega)

end

/-- Lemma `st:terminal-all:interpolation`. The scale selection, and the
estimates with one constant for all balls of radius at least one. -/
theorem interpolation (m : ℕ) :
    (∀ A Y : ℝ, 0 ≤ A → A ≤ Y → (A = 0 → Y = 0) → (m = 0 → Y = A) →
      ∃ R : ℝ, 1 ≤ R ∧ A * R ^ (2*m) = Y) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A R ρ : ℝ, 0 ≤ A → 1 ≤ R → 1 ≤ ρ →
      (∀ l u, Input m A R ρ l u → ∀ i ≤ m, unweightedNorm (Weighted.ball ρ) (l+i) u ≤
        ENNReal.ofReal (C * (A * R ^ (2*i)))) ∧
      (∀ l u, Input m A R ρ l u → ∀ (b : ℕ) (J : List (Fin 3)), J.length = l - 1 + b →
        (b ≤ m + 1 → eLpNorm (Sobolev.directional (J.map axis) u) 2 (vol (Weighted.ball ρ)) ≤
          ENNReal.ofReal (C * (A * R ^ (2*(b-1))))) ∧
        (b ≤ m → eLpNorm (Sobolev.directional (J.map axis) u) 6 (vol (Weighted.ball ρ)) ≤
          ENNReal.ofReal (C * (A * R ^ (2*b)))) ∧
        (b < m → eLpNorm (Sobolev.directional (J.map axis) u) ⊤ (vol (Weighted.ball ρ)) ≤
          ENNReal.ofReal (C * (A * R ^ (2*(b+1)))))) ∧
      ∀ j ≤ m, ∀ d, 2 ≤ d → ∀ (l b : Fin d → ℕ) (u : Fin d → X → ℝ) (J : Fin d → List (Fin 3)),
        (∀ i, Input m A R ρ (l i) (u i)) → (∀ i, (J i).length = l i - 1 + b i) →
        ∑ i, (b i + 1) = j + 2 →
          eLpNorm (fun x => ∏ i, Sobolev.directional ((J i).map axis) (u i) x) 2
            (vol (Weighted.ball ρ)) ≤ ENNReal.ofReal (C * A ^ d * R ^ (2*j-1)) := by
  refine ⟨fun A Y hA h h₀ hm => scale m hA h h₀ hm,constant m,constant_ge m,
    fun A R ρ hA hR hρ => ⟨fun l u hu i hi => orders hA hR hρ hu hi,
      fun l u hu b J hJ => derivatives hA hR hρ ⟨l,u,hu,J,hJ,rfl⟩,
      fun j hj d hd l b u J hu hJ hs => ?_⟩⟩
  exact products hA hR hρ hj hd (fun i => ⟨l i,u i,hu i,J i,hJ i,rfl⟩) hs

end Curvature.Terminal.Interpolation
