import Curvature.Parabolic.Interior.Mixed.Equation

/-!
# Scalar right-hand sides after differentiation

For `st:fd023-1:local-mixed`, one common estimate controls the four
principal products, two drift products, potential and force. Keeping
the leading part on the left costs just one extra space derivative.
Solving for a time derivative costs two.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed

def cost (n : ℕ) (B : ℝ) : ℝ := 7 * 2^n * B + B

theorem cost_nonneg (n : ℕ) {B : ℝ} (hb : 0 ≤ B) : 0 ≤ cost n B := by
  unfold cost
  positivity

private theorem abs_pair {u : Fin 2 → ℝ} {a : ℝ} (h : ∀ i, |u i| ≤ a) :
    |∑ i, u i| ≤ 2*a := by
  rw [Fin.sum_univ_two,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h 0) (h 1))

private theorem total {u v : Fin 2 → Fin 2 → ℝ} {w : Fin 2 → ℝ} {g f A B : ℝ}
    (hu : ∀ i j, |u i j - v i j| ≤ A) (hw : ∀ i, |w i| ≤ A)
    (hg : |g| ≤ A) (hf : |f| ≤ B) :
    |(∑ i, ∑ j, u i j) + (∑ i, w i) + g + f - ∑ i, ∑ j, v i j| ≤ 7*A + B := by
  rw [add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hh : |∑ i, ∑ j, (u i j - v i j)| ≤ 2*(2*A) :=
    abs_pair fun i => abs_pair (hu i)
  refine (abs_add_le ..).trans (le_trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add hh (abs_pair hw))) hg)) hf) ?_)
  exact le_of_eq (by ring)

namespace Problem
variable {R M B T : ℝ} {n : ℕ} (p : Problem R M B n) {x : Event} {l : Word}

def Known (x : Event) (l : Word) (d : ℕ) (T : ℝ) :=
  ∀ k : Word, k.length ≤ l.length + d → clocks k ≤ clocks l → |jet k p.u x| ≤ T

theorem Known.lower {p : Problem R M B n} {d : ℕ} (h : p.Known x l d T) :
    Bound x l p.u T :=
  fun k hk ht => h k (by omega) ht

theorem Known.space {p : Problem R M B n} {d : ℕ} (h : p.Known x l d T)
    (a : Word) (ha : a.length ≤ d) (ht : clocks a = 0) :
    Bound x l (jet a p.u) T := by
  intro k hk hk'
  rw [← jet_append]
  exact h _ (by rw [List.length_append]; omega) (by rw [clocks_append,ht,add_zero]; exact hk')

theorem Known.lower_space {p : Problem R M B n} (h : p.Known x l 1 T) (i j : Fin 2) :
    Lower x l (jet [some i,some j] p.u) T := by
  intro k hk hk'
  rw [← jet_append]
  exact h _ (by simp; omega) (by simpa)

theorem a_bound (hl : l.length ≤ n) (hx : x ∈ Q p.z R) (i j : Fin 2) :
    Bound x l (p.a i j) B := fun k hk _ => (p.control k (hk.trans hl) x hx).1 i j

private theorem terms (hb : 0 ≤ B) (hl : l.length ≤ n) (hx : x ∈ Q p.z R)
    (ht : p.η ≤ T) {d : ℕ} (hd : 1 ≤ d) (hk : p.Known x l d T) (v : Fin 2 → Fin 2 → ℝ)
    (hu : ∀ i j, |jet l (p.second i j) x - v i j| ≤ 2^l.length * B * T) :
    |jet (none::l) p.u x - ∑ i, ∑ j, v i j| ≤ cost n B * T := by
  have hw (i) : |jet l (p.first i) x| ≤ 2^l.length * B * T :=
    product p.opened (p.b_smooth i) (smooth p.opened p.state [some i]) (p.inside hx) hb
      (fun k hk _ => (p.control k (hk.trans hl) x hx).2.1 i)
      (hk.space _ hd (by simp))
  have hg : |jet l (fun y => p.c y * p.u y) x| ≤ 2^l.length * B * T :=
    product p.opened p.scalar p.state (p.inside hx) hb
      (fun k hk _ => (p.control k (hk.trans hl) x hx).2.2.1) hk.lower
  have hf := (p.control l hl x hx).2.2.2.trans (mul_le_mul_of_nonneg_left ht hb)
  rw [p.differentiated _ (p.inside hx)]
  refine (total (u := fun i j => jet l (p.second i j) x)
    (w := fun i => jet l (p.first i) x) hu hw hg hf).trans ?_
  have hT := p.pos.le.trans ht
  have hh : (2:ℝ)^l.length * B * T ≤ 2^n * B * T :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hb) hT
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 7))
    (le_refl (B*T))).trans_eq (by unfold cost; ring)

theorem temporal (hb : 0 ≤ B) (hl : l.length ≤ n) (hx : x ∈ Q p.z R)
    (ht : p.η ≤ T) (hk : p.Known x l 2 T) :
    |jet (none::l) p.u x| ≤ cost n B * T := by
  have h := p.terms hb hl hx ht (by decide : 1 ≤ 2) hk (fun _ _ => 0) (by
    intro i j
    rw [sub_zero]
    exact product p.opened (p.a_smooth i j) (smooth p.opened p.state [some i,some j]) (p.inside hx)
      hb (p.a_bound hl hx i j) (hk.space _ le_rfl (by simp)))
  simpa only [Finset.sum_const_zero,sub_zero] using h

theorem spatial_rhs (hb : 0 ≤ B) (hl : l.length ≤ n) (hx : x ∈ Q p.z R)
    (ht : p.η ≤ T) (hk : p.Known x l 1 T) :
    |L p.A 0 (jet l p.u) x| ≤ cost n B * T := by
  let v (i j : Fin 2) := p.a i j x * jet l (jet [some i,some j] p.u) x
  have he (i j) : v i j = p.A x i j • D (D (jet l p.u)) x i j := by
    rw [second_eq p.opened (smooth p.opened p.state l) (p.inside hx)]
    unfold v
    rw [commute p.opened p.state l _ (p.inside hx)]
    rfl
  have hh := p.terms hb hl hx ht le_rfl hk v (fun i j =>
    commutator p.opened (p.a_smooth i j) (smooth p.opened p.state [some i,some j]) (p.inside hx)
      hb (p.pos.le.trans ht) (p.a_bound hl hx i j) (hk.lower_space i j))
  simp only [he] at hh
  simp only [L,Pi.zero_apply,PiLp.zero_apply,zero_smul,Finset.sum_const_zero,sub_zero]
  exact hh

end Problem
end Curvature.Parabolic.Interior.Mixed
