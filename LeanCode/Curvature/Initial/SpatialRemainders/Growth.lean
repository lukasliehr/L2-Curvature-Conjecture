import Curvature.Initial.SpatialRemainders.Setting

/-!
# Differentiated coefficients below top order

Lemma 72.20, `st:fd096-2:spatial-remainders`. Only the last
available derivative may involve H. A pure horizontal word
keeps the assigned bound δ, which is η for a differentiated source.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders

def budget (m : ℕ) (K L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => budget m K L n + 3 * 2^m * (budget m K L n * K)

def growth (m : ℕ) (H δ : ℝ) (n : ℕ) := if n+1 < m then δ else δ+H

theorem scalar_sum {a b C D : ℝ} {c : Fin 2 → ℝ} (ha : |a| ≤ C) (hb : |b| ≤ D)
    (hc : ∀ i, |c i| ≤ D) : |a+b+∑ i, c i| ≤ C + 3*D := by
  rw [Fin.sum_univ_two]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add ha hb))
    ((abs_add_le ..).trans (add_le_add (hc _) (hc _)))).trans_eq (by ring))

namespace Point
variable {m : ℕ} {K L : ℝ} (p : Point m K L)

include p in
theorem K_nonneg : 0 ≤ K := zero_le_one.trans p.lower
include p in
theorem L_nonneg : 0 ≤ L := zero_le_one.trans p.outer

include p in
theorem budget_nonneg (n : ℕ) : 0 ≤ budget m K L n := by
  induction n with
  | zero => exact p.L_nonneg
  | succ n ih =>
    rw [budget]
    exact add_nonneg ih (mul_nonneg (by positivity) (mul_nonneg ih p.K_nonneg))

include p in
theorem budget_mono : Monotone (budget m K L) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [budget]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (mul_nonneg (p.budget_nonneg i) p.K_nonneg))

theorem grow_le {d : ℝ} (n : ℕ) : d ≤ growth m p.H d n := by
  unfold growth
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.H_nonneg

theorem grow_mul {d : ℝ} (hd : p.η ≤ d) {n k : ℕ} (hn : n < m) (hk : k ≤ n+1) :
    rate m p.η p.H p.Z k ≤ growth m p.H d n := by
  by_cases h : k < m
  · rw [rate,if_pos h]
    exact hd.trans (p.grow_le n)
  have he : k = m := by omega
  rw [rate,if_neg h,if_pos he,growth,if_neg (by omega)]
  exact le_add_of_nonneg_left (p.size.1.le.trans hd)

theorem full (n : ℕ) (hn : n < m) {f : Coef} {d : ℝ}
    (hd : p.η ≤ d) (hf : ContDiffOn ℝ ∞ f p.O)
    (h : Good (p.graph p.x) n L f) (hy : Pure (p.graph p.x) n (L*d) f)
    (hz : |p.eval f p.x| ≤ L*d)
    (l : Word) (hl : l.length ≤ n) :
    |J l (p.eval f) p.x| ≤ budget m K L n * growth m p.H d l.length := by
  induction n generalizing f d l with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    exact hz.trans (mul_le_mul_of_nonneg_left (p.grow_le _) p.L_nonneg)
  | succ n ih =>
    induction l using List.reverseRecOn with
    | nil =>
      exact hz.trans (mul_le_mul (p.budget_mono (Nat.zero_le _)) (p.grow_le _)
        (p.size.1.le.trans hd) (p.budget_nonneg _))
    | append_singleton l i _ =>
      have hl' : l.length ≤ n := by simpa using hl
      have ha := ih (by omega) hd (p.der_smooth hf (Y i))
        (h.next (Or.inr (Or.inl ⟨i,rfl⟩)) (Nat.lt_succ_self n))
        (hy.next i (Nat.lt_succ_self n)).1 (hy.next i (Nat.lt_succ_self n)).2 l hl'
      rw [growth,if_pos (by omega)] at ha
      let G := growth m p.H d (l.length+1)
      have hd' : d ≤ G := p.grow_le _
      have hg := p.size.1.le.trans (hd.trans hd')
      let U := budget m K L n
      have hu : 0 ≤ U := p.budget_nonneg _
      have hb (a : Source) (hₐ : coordinate a) (k : Word) (hk : k.length ≤ n) :
          |J k (p.eval (der a f)) p.x| ≤ U := by
        have hg' := h.next hₐ (Nat.lt_succ_self n)
        have hh := ih (by omega) p.size.2 (p.der_smooth hf a) hg' hg'.pure
          (by rw [mul_one]; exact hg'.value) k hk
        rwa [growth,if_pos (by omega),mul_one] at hh
      have hm (a : Source) (hₐ : coordinate a) (g : Scalar) (hs : ContDiffOn ℝ ∞ g p.Ω)
          (hb' : ∀ k : Word, k.length ≤ l.length → |J k g p.x| ≤ K * G) :
          |J l (fun y => p.eval (der a f) y * g y) p.x| ≤ 2^m * (U * K * G) := by
        refine (product p.opened (p.eval_smooth (p.der_smooth hf a)) hs p.inside l
          (M := U * K * G) ?_).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega)) (mul_nonneg (mul_nonneg hu p.K_nonneg) hg))
        intro k t he
        rw [mul_assoc U]
        exact mul_le_mul (hb a hₐ k (by omega)) (hb' t (by omega)) (abs_nonneg _) hu
      have hb' := hm B (Or.inl rfl) _ (p.first_smooth i) (fun k hk =>
        (p.first_estimate k i (by omega)).trans (mul_le_mul_of_nonneg_left
          (p.grow_mul hd (by omega : l.length+1 < m) (by omega)) p.K_nonneg))
      have hp (a : Fin 2) := hm (P a) (Or.inr (Or.inr ⟨a,rfl⟩)) _ (p.second_smooth i a)
        (fun k hk => (p.second_estimate k i a (by omega)).trans (mul_le_mul_of_nonneg_left
          (p.grow_mul hd (by omega : l.length+1 < m) (by omega)) p.K_nonneg))
      rw [p.expanded hf,List.length_append,List.length_singleton,budget]
      exact (scalar_sum (ha.trans (mul_le_mul_of_nonneg_left hd' hu)) hb' hp).trans_eq
        (by unfold G U; ring)

end Point
end Curvature.Initial.SpatialRemainders
