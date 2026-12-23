import Curvature.Einstein.EuclideanNorms.Basic
import Curvature.Terminal.Interpolation.Uniform

/-!
# All integer orders on a ball

For `st:terminal-all:interpolation`. Interpolation on each derivative
of order at most `k` gives log convexity of the Sobolev norms up to one
constant. A discrete maximum principle for the quotient by the geometric
scale then bounds all intermediate orders.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Interpolation

open Harmonic (X)
open Mixed (unitIndex)
open Sobolev (axis coordinateDirections)
open Weighted (Index JetIndex unweightedNorm MemSobolev degree derivative vol)

/-- The discrete maximum principle. Both ends lie below the scale and
the interior is log convex up to the factor `c`. -/
theorem log_convex {m : ℕ} {A R c : ℝ} {a : ℕ → ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hc : 2 ≤ c)
    (h₀ : a 0 ≤ A) (h₁ : a m ≤ A * R ^ (2*m)) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, i + 1 < m → a (i+1) ^ 2 ≤ c * a i * a (i+2)) {i : ℕ} (hi : i ≤ m) :
    a i ≤ c ^ (i*(m-i)) * (A * R ^ (2*i)) := by
  have hR₀ : 0 < R := one_pos.trans_le hR
  have hc₀ : 0 < c := two_pos.trans_le hc
  let w (i : ℕ) : ℝ := R ^ (2*i) * c ^ (i*(m-i))
  have hw (i : ℕ) : 0 < w i := by positivity
  let B (i : ℕ) : ℝ := a i / w i
  have hB (i : ℕ) : 0 ≤ B i := div_nonneg (ha i) (hw i).le
  have he (i : ℕ) : a i = B i * w i := (div_mul_cancel₀ _ (hw i).ne').symm
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.range (m+1)) B ⟨0,by simp⟩
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmain : B k ≤ A := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have : w 0 = 1 := by simp [w]
      simpa [B,this] using h₀
    rcases hk'.eq_or_lt with rfl | hlt
    · have : w k = R ^ (2*k) := by simp [w]
      rw [show B k = a k / w k from rfl,this]
      exact (div_le_iff₀ (by positivity)).mpr h₁
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 1 := ⟨k-1,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ n, m = j + n + 2 := ⟨m-j-2,by omega⟩
    have h1 := hmax j (Finset.mem_range.mpr (by omega))
    have h2 := hmax (j+2) (Finset.mem_range.mpr (by omega))
    have hs := h j (by omega)
    have hww : c ^ 2 * (w j * w (j+2)) = w (j+1) ^ 2 := by
      have e₁ : j + n + 2 - j = n + 2 := by omega
      have e₂ : j + n + 2 - (j+2) = n := by omega
      have e₃ : j + n + 2 - (j+1) = n + 1 := by omega
      simp only [w,e₁,e₂,e₃]
      rw [show c ^ 2 * (R ^ (2*j) * c ^ (j*(n+2)) * (R ^ (2*(j+2)) * c ^ ((j+2)*n))) =
        (R ^ (2*j) * R ^ (2*(j+2))) * (c ^ 2 * c ^ (j*(n+2)) * c ^ ((j+2)*n)) by ring,
        ← pow_add,← pow_add,← pow_add,mul_pow,← pow_mul,← pow_mul]
      congr 2 <;> ring
    rw [he (j+1),he j,he (j+2)] at hs
    have hq : c * B (j+1) ^ 2 ≤ B j * B (j+2) := by
      have hww' : 0 < w j * w (j+2) := mul_pos (hw _) (hw _)
      have : c * (c * B (j+1) ^ 2) * (w j * w (j+2)) ≤ c * (B j * B (j+2)) * (w j * w (j+2)) := by
        calc c * (c * B (j+1) ^ 2) * (w j * w (j+2))
            = B (j+1) ^ 2 * (c ^ 2 * (w j * w (j+2))) := by ring
          _ = (B (j+1) * w (j+1)) ^ 2 := by rw [hww]; ring
          _ ≤ _ := hs
          _ = _ := by ring
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_right this hww') hc₀
    have hp : B j * B (j+2) ≤ B (j+1) ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 (hB _) (hB _)
    have hz : B (j+1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (B (j+1))]
    exact (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hz (sq_nonneg _))).le.trans hA
  have hb := (hmax i (Finset.mem_range.mpr (by omega))).trans hmain
  calc a i = B i * w i := he i
    _ ≤ A * w i := mul_le_mul_of_nonneg_right hb (hw i).le
    _ = _ := by simp only [w]; ring

variable {f : X → ℝ} {ρ : ℝ}

/-- The Sobolev norm of order `n` on the ball of radius `ρ`, as a real number. -/
def order (ρ : ℝ) (n : ℕ) (f : X → ℝ) : ℝ := (unweightedNorm (Weighted.ball ρ) n f).toReal

theorem order_nonneg (n : ℕ) (f : X → ℝ) : 0 ≤ order ρ n f := ENNReal.toReal_nonneg

theorem Near.finite (hf : Near ρ f) (n : ℕ) : unweightedNorm (Weighted.ball ρ) n f ≠ ⊤ :=
  (hf.mem n).2.ne

theorem order_mono (hf : Near ρ f) {n k : ℕ} (h : n ≤ k) : order ρ n f ≤ order ρ k f :=
  ENNReal.toReal_mono (hf.finite k) (Extension.Classical.Boundary.unweighted_mono _ _ h)

theorem order_zero (hf : Near ρ f) :
    (eLpNorm f 2 (vol (Weighted.ball ρ))).toReal ≤ order ρ 0 f :=
  ENNReal.toReal_mono (hf.finite 0) (Weighted.value_le_unweightedNorm _ 0 f)

/-- A derivative along a word costs its length. -/
theorem order_word (hf : Near ρ f) (J : List (Fin 3)) (n : ℕ) :
    order ρ n (Sobolev.directional (J.map axis) f) ≤ order ρ (n + J.length) f := by
  refine ENNReal.toReal_mono (hf.finite _) ?_
  have h := word_norm_le (s := n) (hf.smooth (n + J.length))
    (fun i : Fin J.length => J.get i) le_rfl
  rwa [show Weighted.directions (fun i : Fin J.length => J.get i) = J.map axis by
    rw [Weighted.directions,List.ofFn_get]; rfl] at h

/-- The number of multi-indices of order at most `n`. -/
def count (n : ℕ) : ℝ := (Fintype.card (JetIndex n) : ℝ)

theorem count_mono {n k : ℕ} (h : n ≤ k) : count n ≤ count k := by
  refine Nat.cast_le.mpr (Fintype.card_le_of_injective
    (fun α : JetIndex n => (⟨α.val,Weighted.mem_indices.mpr
      ((Weighted.mem_indices.mp α.property).trans h)⟩ : JetIndex k)) fun α γ h =>
        Subtype.ext (congrArg Subtype.val h :))

theorem count_nonneg (n : ℕ) : 0 ≤ count n := Nat.cast_nonneg _

/-- Every multi-index of order at most `k+1` is a first or zeroth
derivative of one of order at most `k`. -/
theorem index_split {k : ℕ} (β : JetIndex (k+1)) :
    ∃ α : Index, degree α ≤ k ∧ ∃ γ : Index, degree γ ≤ 1 ∧ γ + α = β.val := by
  have hβ := Weighted.mem_indices.mp β.property
  by_cases h : degree β.val ≤ k
  · exact ⟨β.val,h,0,by simp,zero_add _⟩
  have hpos : ∃ i, β.val i ≠ 0 := by
    by_contra! hz
    exact h (by rw [show β.val = 0 from funext hz]; simp)
  obtain ⟨i,hi⟩ := hpos
  have he : (β.val - unitIndex i) + unitIndex i = β.val := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [unitIndex]
      omega
    · simp [unitIndex,hj]
  refine ⟨β.val - unitIndex i,?_,unitIndex i,?_,by rw [add_comm]; exact he⟩
  · have hd := congrArg degree he
    rw [Weighted.degree_step] at hd
    omega
  · have hd := Weighted.degree_step 0 i
    rw [zero_add,Weighted.degree_zero] at hd
    omega

/-- One derivative of order at most `k+1`, through a first derivative
of a word of length at most `k`. -/
theorem derivative_step (h : 1 ≤ ρ) (hf : Near ρ f) {k : ℕ} (β : JetIndex (k+1)) :
    (eLpNorm (derivative (Weighted.ball ρ) β.val f) 2 (vol (Weighted.ball ρ))).toReal ^ 2 ≤
      stepConstant * order ρ k f * order ρ (k+2) f := by
  obtain ⟨α,hα,γ,hγ,he⟩ := index_split β
  have hv : Near ρ (Sobolev.directional (coordinateDirections α) f) := hf.directional _
  have hd : derivative (Weighted.ball ρ) γ (Sobolev.directional (coordinateDirections α) f)
      =ᵐ[vol (Weighted.ball ρ)] derivative (Weighted.ball ρ) β.val f := by
    rw [← he]
    exact derivative_directional (hf.smooth (k+1)) (List.Perm.refl _) (by omega)
  have hle := ENNReal.toReal_mono (hv.finite 1) (Weighted.partial_le_unweightedNorm
    (Weighted.ball ρ) (Sobolev.directional (coordinateDirections α) f) hγ)
  rw [eLpNorm_congr_ae hd] at hle
  have hn (s : ℕ) : order ρ s (Sobolev.directional (coordinateDirections α) f) ≤
      order ρ (k+s) f :=
    (ENNReal.toReal_mono (hf.finite _) (directional_norm_le (s := s) (hf.smooth (s + degree α))
      (List.Perm.refl _) le_rfl)).trans (order_mono hf (by omega))
  have h0 := (order_zero hv).trans (hn 0)
  have h2 := hn 2
  have hs := step_le h (hv.mem 2)
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  refine (hsq.trans hs).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left h0 stepConstant_nonneg) h2
    (order_nonneg _ _) (mul_nonneg stepConstant_nonneg (order_nonneg _ _))

/-- Log convexity of the Sobolev norms, uniformly for radii at least one. -/
theorem order_step (h : 1 ≤ ρ) (hf : Near ρ f) (k : ℕ) :
    order ρ (k+1) f ^ 2 ≤ count (k+1) * stepConstant * order ρ k f * order ρ (k+2) f := by
  have ht (β : JetIndex (k+1)) := (Weighted.unweightedNorm_finite_iff.mp (hf.mem (k+1)).2 β).ne
  rw [order,← ENNReal.toReal_pow,Weighted.unweightedNorm_sq,Weighted.unweightedSq,
    ENNReal.toReal_sum fun β _ => ENNReal.pow_ne_top (ht β)]
  simp only [ENNReal.toReal_pow]
  refine (Finset.sum_le_sum fun β _ => derivative_step h hf β).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]
  ring

end Curvature.Terminal.Interpolation
