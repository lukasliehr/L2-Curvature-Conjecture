import Curvature.Sobolev.Product.Step

/-!
# Counting the differentiated products

The product estimate is proved by peeling off the first letter
of the word. At order k, input orders a,b cost a factor 2^k
whenever each is at least k and a+b ≥ k+3. Indeed the remaining
regularity of the two undifferentiated lists then leaves at least
two derivatives on one of them.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def c (s : ℝ) := (embeddingConstant 2 s).toReal

theorem c_nonneg (s : ℝ) : 0 ≤ c s := ENNReal.toReal_nonneg

theorem represent {s : ℝ} (hs : (↑(2:ℕ):ℝ)/2 < s) (u : 𝓢(X,E)) :
    Hs.realRepresentative (Hs.ofRealSchwartz s u) = u := by
  have ht : 0 ≤ s := (by positivity : 0 ≤ (↑(2:ℕ):ℝ)/2).trans hs.le
  symm
  apply Hs.realRepresentative_unique hs _ (hs₀ := ht) u.continuous
  rw [Hs.realPhysical_ofSchwartz]
  exact (u.coeFn_toLp 2).symm

theorem point_bound (u : 𝓢(X,E)) (x : X) : ‖u x‖ ≤ c 2 * size 2 u := by
  have ht : (↑(2:ℕ):ℝ)/2 < 2 := by norm_num
  have hh := Hs.realRepresentative_bound ht (Hs.ofRealSchwartz 2 u) x
  rw [represent ht] at hh
  simpa only [c,size,Nat.cast_ofNat] using hh

theorem undifferentiated (u v : 𝓢(X,E)) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, ‖u x‖ ≤ B) :
    size 0 (dot u v) ≤ B * size 0 v := by
  rw [size_zero,size_zero]
  have h : eLpNorm (dot u v) 2 volume ≤ ENNReal.ofReal B * eLpNorm v 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    rw [dot_apply]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _))
  have hf := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B)) (v.memLp 2 volume).2
  exact (ENNReal.toReal_mono hf.ne h).trans_eq (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb])

theorem undifferentiated_left (u v : 𝓢(X,E)) {a b : ℕ} (ha : 2 ≤ a) :
    size 0 (dot u v) ≤ c 2 * size a u * size b v :=
  (undifferentiated u v (mul_nonneg (c_nonneg _) (size_nonneg _ _)) (point_bound u)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (size_mono ha u) (c_nonneg _))
      (size_mono (Nat.zero_le _) v) (size_nonneg _ _)
      (mul_nonneg (c_nonneg _) (size_nonneg _ _)))

theorem coarse {k a b : ℕ} (ha : k ≤ a) (hb : k ≤ b) (ht : k+3 ≤ a+b) (u v : 𝓢(X,E)) :
    size k (dot u v) ≤ 2^k * c 2 * size a u * size b v := by
  induction k generalizing a b u v with
  | zero =>
    rw [pow_zero,one_mul]
    by_cases h : 2 ≤ a
    · exact undifferentiated_left u v h
    · rw [dot_comm,mul_right_comm]
      exact undifferentiated_left v u (by omega)
  | succ k ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    have h₀ := c_nonneg 2
    have hu := size_nonneg (a+1) u
    have hv := size_nonneg (b+1) v
    refine (step (m := b) (n := b) (l := a) u v
      (A := 2^k * c 2 * size (a+1) u) (B := 0) (C := 2^k * c 2 * size (b+1) v)
      (by positivity) le_rfl (by positivity) (fun w => ?_) (fun w => ?_)).trans_eq (by ring)
    · rw [zero_mul,add_zero]
      exact ih (by omega) (by omega) (by omega) u w
    · rw [mul_right_comm _ (size (b+1) v)]
      exact ih (by omega) (by omega) (by omega) w v

end Curvature.Sobolev.Product
