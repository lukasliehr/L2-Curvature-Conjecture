import Curvature.Parabolic.Interior.Mixed.Induction

/-!
# Finite coefficient budgets

Lemma `st:fd023-1:local-mixed`. For a weighted output order n,
only the first n+1 entries of the given sequence of bounds enter
the problem. The Euclidean length of the full mixed array uses
all words, including both orders of each pair of directions.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed
open Graph (Plane)

def budget (K : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), |K j|

theorem budget_nonneg (K : ℕ → ℝ) (n : ℕ) : 0 ≤ budget K n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem budget_le (K : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) : K j ≤ budget K n :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem budget_congr {K H : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ n, K j = H j) :
    budget K n = budget H n :=
  Finset.sum_congr rfl fun j hj => congrArg abs (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

structure Inputs (R M : ℝ) (K : ℕ → ℝ) (n : ℕ) where
  z : Event
  η : ℝ
  pos : 0 < η
  small : η ≤ 1
  u : Event → ℝ
  A : MatrixField
  V : Event → Plane
  c : Event → ℝ
  F : Event → ℝ
  smooth : ∃ Ω : Set Event, IsOpen Ω ∧ Q z R ⊆ Ω ∧ ContDiffOn ℝ ∞ u Ω ∧
    ContDiffOn ℝ ∞ A Ω ∧ ContDiffOn ℝ ∞ V Ω ∧ ContDiffOn ℝ ∞ c Ω ∧
    ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω, dt u x = principal A u x + drift V u x + c x * u x + F x
  elliptic : ∀ x ∈ Q z R, Elliptic (A x)
  value : ∀ x ∈ Q z R, |u x| ≤ M * η
  control : ∀ l : Word, l.length ≤ n → ∀ x ∈ Q z R,
    (∀ i j, |jet l (fun y => A y i j) x| ≤ K l.length) ∧
    (∀ i, |jet l (fun y => V y i) x| ≤ K l.length) ∧
    |jet l c x| ≤ K l.length ∧ |jet l F x| ≤ K l.length * η

def Inputs.problem {R M : ℝ} {K : ℕ → ℝ} {n : ℕ} (p : Inputs R M K n) :
    Problem R M (budget K n) n where
  z := p.z
  η := p.η
  pos := p.pos
  small := p.small
  u := p.u
  A := p.A
  V := p.V
  c := p.c
  F := p.F
  Ω := p.smooth.choose
  opened := p.smooth.choose_spec.1
  inside := p.smooth.choose_spec.2.1
  state := p.smooth.choose_spec.2.2.1
  matrix := p.smooth.choose_spec.2.2.2.1
  vector := p.smooth.choose_spec.2.2.2.2.1
  scalar := p.smooth.choose_spec.2.2.2.2.2.1
  source := p.smooth.choose_spec.2.2.2.2.2.2.1
  equation := p.smooth.choose_spec.2.2.2.2.2.2.2
  elliptic := p.elliptic
  value := p.value
  control l hl x hx := by
    obtain ⟨ha,hv,hc,hf⟩ := p.control l hl x hx
    have hh := budget_le K hl
    exact ⟨fun i j => (ha i j).trans hh,fun i => (hv i).trans hh,hc.trans hh,
      hf.trans (mul_le_mul_of_nonneg_right hh p.pos.le)⟩

def mixed (t : ℕ) (β : List (Fin 2)) : Word := List.replicate t none ++ spatial β

theorem mixed_order (t : ℕ) (β : List (Fin 2)) : order (mixed t β) = β.length + 2*t := by
  have hh : clocks (List.replicate t none) = t := by simp [clocks]
  simp only [order,mixed,List.length_append,List.length_replicate,length_spatial,
    clocks_append,clocks_spatial,hh]
  omega

def full (n : ℕ) (u : Event → ℝ) (x : Event) : EuclideanSpace ℝ (Fin n → Letter) :=
  WithLp.toLp 2 fun l => jet (List.ofFn l) u x

theorem full_bound {n : ℕ} {u : Event → ℝ} {x : Event} {B : ℝ}
    (h : ∀ l : Word, l.length ≤ n → |jet l u x| ≤ B) :
    ‖full n u x‖ ≤ (Fintype.card (Fin n → Letter) : ℝ) * B :=
  norm_le _ fun l => h (List.ofFn l) (by simp)

end Curvature.Parabolic.Interior.Mixed
