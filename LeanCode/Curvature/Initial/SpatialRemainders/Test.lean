import Curvature.Initial.SpatialRemainders.Equation
import Curvature.Initial.SpatialRemainders.Array

/-!
# The hypotheses in ordered Cartesian slots

Lemma 72.20, `st:fd096-2:spatial-remainders`. The array lengths
use all ordered spatial slots. For the coefficients use the six
coordinate directions of time, space, height and slope. This includes
time derivatives even though none of them enters the spatial bound.
-/

open Filter Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event D)
open Sobolev (directional)
open Parabolic.Interior

abbrev Index := Option (Fin 2) ⊕ Option (Fin 2)

def direction : Index → Source
  | .inl none => ((1,0),0,0)
  | .inl (some i) => Y i
  | .inr none => B
  | .inr (some i) => P i

def length {ι : Type} [Fintype ι] (v : ι → Source) (f : Coef) (n : ℕ) (x : Source) :=
  Real.sqrt (∑ a : Fin n → ι, directional ((List.ofFn a).map v) f x ^ 2)

def matrixLength (A : MatrixCoef) (n : ℕ) (x : Source) :=
  Real.sqrt (∑ i, ∑ j, length direction (entry A i j) n x ^ 2)

theorem length_le {ι : Type} [Fintype ι] (v : ι → Source) (f : Coef) (l : List ι) (x : Source) :
    |directional (l.map v) f x| ≤ length v f l.length x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  simpa only [List.ofFn_get] using Finset.single_le_sum
    (f := fun a : Fin l.length → ι => directional ((List.ofFn a).map v) f x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l.get)

theorem matrix_le (A : MatrixCoef) (n : ℕ) (x : Source) (i j : Fin 2) :
    length direction (entry A i j) n x ≤ matrixLength A n x := by
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (f := fun k => length direction (entry A i k) n x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, length direction (entry A k l) n x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem decode (l : List Source) (h : ∀ v ∈ l, coordinate v) :
    ∃ k : List Index, k.map direction = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons v l ih =>
    obtain ⟨k,rfl⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rcases h v (by simp) with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨.inr none :: k,rfl⟩
    · exact ⟨.inl (some i) :: k,rfl⟩
    · exact ⟨.inr (some i) :: k,rfl⟩

theorem good_of_length {m : ℕ} {L : ℝ} {x : Source} {f : Coef}
    (h : ∀ n ≤ m, length direction f n x ≤ L) : Good x m L f := by
  intro l hl hc
  obtain ⟨k,rfl⟩ := decode l hc
  exact (length_le _ _ _ _).trans (h _ (by simpa using hl))

namespace Graph
variable (p : Graph) {x : Event} {m : ℕ} {K L η : ℝ}
    {A : MatrixCoef} {F : Coef}

structure Test (A : MatrixCoef) (F : Coef) (x : Event) (m : ℕ) (K L η : ℝ) : Prop where
  inside : x ∈ p.Ω
  size : η ∈ Ioc 0 1
  low : ∀ j < m, ‖p.array j x‖ ≤ K*η
  matrix : ∀ j ≤ m, matrixLength A j (p.graph x) ≤ L
  source : ∀ j ≤ m, length direction F j (p.graph x) ≤ L
  pure : ∀ j ≤ m, 0 < j → length Y F j (p.graph x) ≤ L*η

namespace Test
variable {p} (h : p.Test A F x m K L η) (hm : 2 ≤ m) (hk : 1 ≤ K) (hl : 1 ≤ L)

def point (h : p.Test A F x m K L η) (hm : 2 ≤ m) (hk : 1 ≤ K) (hl : 1 ≤ L) :
    Point m K L where
  toGraph := p
  x := x
  inside := h.inside
  η := η
  H := ‖p.array m x‖
  Z := ‖D (p.array m) x‖
  size := h.size
  order := hm
  lower := hk
  outer := hl
  H_nonneg := norm_nonneg _
  Z_nonneg := norm_nonneg _
  bound l he := by
    refine (p.entry_bound x l).trans ?_
    unfold rate
    split
    · exact h.low _ ‹_›
    split
    · rename_i h'
      rw [h']
      exact le_mul_of_one_le_left (norm_nonneg _) hk
    · have h' : l.length = m+1 := by omega
      rw [h',p.array_succ m h.inside]
      exact le_mul_of_one_le_left (norm_nonneg _) hk

theorem tests : (h.point hm hk hl).Tests A F where
  matrix i j := good_of_length (fun n hn => (matrix_le A n _ i j).trans (h.matrix n hn))
  source := good_of_length h.source
  pure l h₁ h₂ := (length_le Y F l _).trans (h.pure _ h₁ h₂)

end Test
end Graph
end Curvature.Initial.SpatialRemainders
