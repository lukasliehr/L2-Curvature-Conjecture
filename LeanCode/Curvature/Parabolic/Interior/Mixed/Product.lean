import Curvature.Parabolic.Interior.Mixed.Words

/-!
# Scalar products and the leading commutator

For `st:fd023-1:local-mixed` the undifferentiated coefficient term
is removed before bounding the principal product. Every remaining
term has strictly fewer derivatives on its second factor. A time
induction also needs the number of time derivatives on that factor.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed
open Graph (Label)

variable {Ω : Set Label} {x : Label} {f g : Label → ℝ} {a b : ℝ} {l : Word}

def Bound (x : Label) (l : Word) (f : Label → ℝ) (a : ℝ) :=
  ∀ k : Word, k.length ≤ l.length → clocks k ≤ clocks l → |jet k f x| ≤ a

def Lower (x : Label) (l : Word) (f : Label → ℝ) (a : ℝ) :=
  ∀ k : Word, k.length < l.length → clocks k ≤ clocks l → |jet k f x| ≤ a

theorem Bound.value (h : Bound x l f a) : |f x| ≤ a := h [] (Nat.zero_le _) (Nat.zero_le _)

theorem Bound.drop {i} (h : Bound x (l++[i]) f a) : Bound x l f a :=
  fun k hk ht => h k (hk.trans (by simp)) (ht.trans (by rw [clocks_append]; omega))

theorem Bound.next {i} (h : Bound x (l++[i]) f a) : Bound x l (jet [i] f) a := by
  intro k hk ht
  rw [← jet_append]
  exact h _ (by simpa) (by rw [clocks_append,clocks_append]; omega)

theorem Lower.drop {i} (h : Lower x (l++[i]) g b) : Bound x l g b :=
  fun k hk ht => h k (by simpa) (ht.trans (by rw [clocks_append]; omega))

theorem Lower.next {i} (h : Lower x (l++[i]) g b) : Lower x l (jet [i] g) b := by
  intro k hk ht
  rw [← jet_append]
  exact h _ (by simpa) (by rw [clocks_append,clocks_append]; omega)

variable (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hx : x ∈ Ω)
include ho hf hg hx

theorem last_product (i : Letter) (l : Word) :
    jet (l++[i]) (fun y => f y * g y) x =
      jet l (fun y => f y * jet [i] g y) x + jet l (fun y => jet [i] f y * g y) x := by
  have he : EqOn (jet [i] (fun y => f y * g y))
      (fun y => f y * jet [i] g y + jet [i] f y * g y) Ω := by
    intro y hy
    change fderiv ℝ (fun y => f y * g y) y (direction i) = _
    rw [fderiv_fun_mul ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)),add_apply,
      smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (g y)]
    rfl
  rw [jet_append,congr ho he l hx]
  exact add ho (hf.mul (smooth ho hg [i])) ((smooth ho hf [i]).mul hg) l hx

variable (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

omit hb in
theorem product (h₁ : Bound x l f a) (h₂ : Bound x l g b) :
    |jet l (fun y => f y * g y) x| ≤ 2^l.length * a * b := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    rw [jet_nil,abs_mul,List.length_nil,pow_zero,one_mul]
    exact mul_le_mul h₁.value h₂.value (abs_nonneg _) ha
  | append_singleton l i ih =>
    rw [last_product ho hf hg hx,List.length_append,List.length_singleton,pow_succ]
    exact (abs_add_le ..).trans ((add_le_add
      (ih hf (smooth ho hg _) h₁.drop h₂.next)
      (ih (smooth ho hf _) hg h₁.next h₂.drop)).trans_eq (by ring))

theorem commutator (h₁ : Bound x l f a) (h₂ : Lower x l g b) :
    |jet l (fun y => f y * g y) x - f x * jet l g x| ≤ 2^l.length * a * b := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => simp; exact mul_nonneg ha hb
  | append_singleton l i ih =>
    rw [last_product ho hf hg hx,jet_append l [i] g,add_sub_right_comm,
      List.length_append,List.length_singleton,pow_succ]
    exact (abs_add_le ..).trans ((add_le_add
      (ih hf (smooth ho hg _) h₁.drop h₂.next)
      (product ho (smooth ho hf _) hg hx ha h₁.next h₂.drop)).trans_eq (by ring))

end Curvature.Parabolic.Interior.Mixed
