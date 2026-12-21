import Curvature.Initial.SpatialRemainders.Product
import Curvature.Initial.SpatialRemainders.Chain

/-!
# The coefficient and spatial derivative tests

Lemma 72.20, `st:fd096-2:spatial-remainders`. Only individual
entries of the given coefficient arrays are needed. Separate the
small positive-order pure y derivatives from the other entries.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event)
open Parabolic.Interior.Mixed (jet smooth spatial)
open Parabolic.Interior
open Sobolev (directional)

def coordinate (v : Source) : Prop := v = B ∨ (∃ i, v = Y i) ∨ ∃ i, v = P i

def Good (x : Source) (n : ℕ) (L : ℝ) (f : Coef) :=
  ∀ l : List Source, l.length ≤ n → (∀ v ∈ l, coordinate v) → |directional l f x| ≤ L

def Pure (x : Source) (n : ℕ) (L : ℝ) (f : Coef) :=
  ∀ l : Word, l.length ≤ n → 0 < l.length → |directional (l.map Y) f x| ≤ L

theorem outer_append (f : Coef) (l : List Source) (v : Source) :
    directional (l++[v]) f = directional l (der v f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,directional,directional,ih]

variable {f : Coef} {x : Source} {L δ : ℝ} {n : ℕ}

theorem Good.value (h : Good x n L f) : |f x| ≤ L :=
  h [] (Nat.zero_le _) (by simp)

theorem Good.pure (h : Good x n L f) : Pure x n (L*1) f := by
  rw [mul_one]
  intro l hl _
  apply h _ (by simpa)
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact Or.inr (Or.inl ⟨i,rfl⟩)

theorem Good.next (h : Good x n L f) {v : Source} (hv : coordinate v) {k : ℕ} (hk : k < n) :
    Good x k L (der v f) := by
  intro l hl hw
  rw [← outer_append]
  apply h _ (by simp; omega)
  intro z hz
  rcases List.mem_append.mp hz with he|he
  · exact hw _ he
  · exact (List.mem_singleton.mp he).symm ▸ hv

theorem Pure.next (h : Pure x n L f) (i : Fin 2) {k : ℕ} (hk : k < n) :
    Pure x k L (der (Y i) f) ∧ |der (Y i) f x| ≤ L := by
  refine ⟨fun l hl _ => ?_,h [i] (by simp; omega) (by simp)⟩
  have he := h (l++[i]) (by simp; omega) (by simp)
  rwa [List.map_append,List.map_singleton,outer_append] at he

def rate (m : ℕ) (η H Z : ℝ) (k : ℕ) := if k < m then η else if k = m then H else Z

structure Point (m : ℕ) (K L : ℝ) extends Graph where
  x : Event
  inside : x ∈ Ω
  η : ℝ
  H : ℝ
  Z : ℝ
  size : η ∈ Ioc 0 1
  order : 2 ≤ m
  lower : 1 ≤ K
  outer : 1 ≤ L
  H_nonneg : 0 ≤ H
  Z_nonneg : 0 ≤ Z
  bound : ∀ l : Word, l.length ≤ m+1 → |J l r x| ≤ K * rate m η H Z l.length

namespace Point
variable {m : ℕ} {K : ℝ} (p : Point m K L)

theorem first_estimate (l : Word) (i : Fin 2) (hl : l.length ≤ m) :
    |J l (p.first i) p.x| ≤ K * rate m p.η p.H p.Z (l.length+1) := by
  change |J l (J [i] p.r) p.x| ≤ _
  rw [← append]
  simpa only [List.length_append,List.length_singleton] using p.bound (l++[i]) (by simp; omega)

theorem second_estimate (l : Word) (i j : Fin 2) (hl : l.length < m) :
    |J l (p.second i j) p.x| ≤ K * rate m p.η p.H p.Z (l.length+2) := by
  change |J l (J [i,j] p.r) p.x| ≤ _
  rw [← append]
  simpa only [List.length_append,List.length_cons,List.length_nil] using p.bound (l++[i,j]) (by simp; omega)

theorem expanded (hf : ContDiffOn ℝ ∞ f p.O) (l : Word) (i : Fin 2) :
    J (l++[i]) (p.eval f) p.x =
      J l (p.eval (der (Y i) f)) p.x +
      J l (fun y => p.eval (der B f) y * p.first i y) p.x +
      ∑ a, J l (fun y => p.eval (der (P a) f) y * p.second i a y) p.x := by
  have h₁ := p.eval_smooth (p.der_smooth hf (Y i))
  have h₂ := (p.eval_smooth (p.der_smooth hf B)).mul (p.first_smooth i)
  have h₃ (a) := (p.eval_smooth (p.der_smooth hf (P a))).mul (p.second_smooth i a)
  rw [append]
  change jet (spatial l) (jet [some i] (p.eval f)) p.x = _
  rw [Mixed.congr p.opened (p.chain hf i) _ p.inside,
    Mixed.add p.opened (h₁.add h₂) (ContDiffOn.sum fun a _ => h₃ a) _ p.inside]
  dsimp only
  rw [
    Mixed.add p.opened h₁ h₂ _ p.inside,
    Mixed.sum (fun a y => p.eval (der (P a) f) y * p.second i a y) p.opened h₃ _ p.inside]

end Point
end Curvature.Initial.SpatialRemainders
