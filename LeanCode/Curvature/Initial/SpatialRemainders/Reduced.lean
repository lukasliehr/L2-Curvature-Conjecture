import Curvature.Initial.SpatialRemainders.Rates

/-!
# The slope term of a composite coefficient

Lemma 72.20, `st:fd096-2:spatial-remainders`. The top slope
derivative is subtracted before estimating the products. This
also handles order one, where the left commutator is empty.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders

theorem Good.drop {x : Source} {m n : ℕ} {L : ℝ} {f : Coef}
    (h : Good x m L f) (hn : n ≤ m) : Good x n L f :=
  fun l hl => h l (hl.trans hn)

theorem product_le {a b C K X Y Z : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (hx : 0 ≤ X)
    (ha : |a| ≤ C * X) (hb : |b| ≤ K * Y) (hz : X*Y ≤ Z) :
    |a| * |b| ≤ C*K*Z := by
  refine (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hc hx)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left hz (mul_nonneg hc hk)

namespace Point
variable {m : ℕ} {K L d : ℝ} {f : Coef} (p : Point m K L)

def lead (f : Coef) (l : Word) :=
  ∑ a, p.eval (der (P a) f) p.x * J l (p.first a) p.x

theorem lower_full {n : ℕ} (hn : n < m) (hf : ContDiffOn ℝ ∞ f p.O)
    (h : Good (p.graph p.x) n L f) (l : Word) (hl : l.length ≤ n) :
    |J l (p.eval f) p.x| ≤ budget m K L m * growth m p.H 1 l.length := by
  exact (p.full n hn p.size.2 hf h h.pure (by rw [mul_one]; exact h.value) l hl).trans
    (mul_le_mul_of_nonneg_right (p.budget_mono hn.le) (zero_le_one.trans (p.grow_le _)))

theorem composite (hd : p.η ≤ d) (hf : ContDiffOn ℝ ∞ f p.O)
    (h : Good (p.graph p.x) m L f) (hy : Pure (p.graph p.x) m (L*d) f)
    (l : Word) (hl : 0 < l.length) (hm : l.length ≤ m) :
    |J l (p.eval f) p.x - p.lead f l| ≤
      budget m K L (m+1) * reduced m p.H d l.length := by
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l i _ =>
    rw [List.length_append,List.length_singleton] at hm ⊢
    let U := budget m K L m
    let G := reduced m p.H d (l.length+1)
    have hu : 0 ≤ U := p.budget_nonneg _
    have hg : 0 ≤ G := p.nonneg_reduced hd _
    have ha := p.full l.length hm hd (p.der_smooth hf (Y i))
      (h.next (Or.inr (Or.inl ⟨i,rfl⟩)) hm) (hy.next i hm).1 (hy.next i hm).2 l le_rfl
    have ha' : |J l (p.eval (der (Y i) f)) p.x| ≤ U * G :=
      ha.trans (mul_le_mul (p.budget_mono (Nat.le_of_succ_le hm))
        (p.reduced_growth _ _) ((p.size.1.le.trans hd).trans (p.grow_le _)) hu)
    have term (v : Source) (hv : coordinate v) (q : Scalar) (k : ℕ)
        (hs : ∀ b : Word, b.length ≤ l.length → |J b q p.x| ≤ K * rate m p.η p.H p.Z (b.length+k))
        (a b : Word) (he : a.length+b.length=l.length) (hk : k=1 ∨ (k=2 ∧ 0 < a.length)) :
        |J a (p.eval (der v f)) p.x| * |J b q p.x| ≤ U * K * G := by
      exact product_le hu p.K_nonneg (zero_le_one.trans (p.grow_le _))
        (p.lower_full hm (p.der_smooth hf v) (h.next hv hm) a (by omega)) (hs b (by omega))
        (by unfold G; rw [← he]; exact p.allocation hd (by omega) hk)
    have hp : 2^l.length * (U*K*G) ≤ 2^m * (U*K*G) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (mul_nonneg (mul_nonneg hu p.K_nonneg) hg)
    have hb := (product p.opened (p.eval_smooth (p.der_smooth hf B)) (p.first_smooth i) p.inside l
      (fun a b he => term B (Or.inl rfl) _ 1 (fun t ht => p.first_estimate t i (by omega))
        a b he (Or.inl rfl))).trans hp
    have hs (j : Fin 2) := (left p.opened (p.eval_smooth (p.der_smooth hf (P j)))
      (p.second_smooth i j) p.inside (mul_nonneg (mul_nonneg hu p.K_nonneg) hg) l
      (fun a b he ha => term (P j) (Or.inr (Or.inr ⟨j,rfl⟩)) _ 2
        (fun t ht => p.second_estimate t i j (by omega)) a b he (Or.inr ⟨rfl,ha⟩))).trans hp
    rw [p.expanded hf,lead,add_sub_assoc,← Finset.sum_sub_distrib,budget]
    simp_rw [append l [i]]
    exact (scalar_sum ha' hb hs).trans_eq (by unfold G U; ring)

end Point
end Curvature.Initial.SpatialRemainders
