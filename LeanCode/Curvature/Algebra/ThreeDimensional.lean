import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature arrays in three dimensions

Lemma 19.6 (`st:bel:three-dim`). The hypotheses only concern the two pairs.
In particular the argument does not require the cyclic identity.
-/


noncomputable section

namespace Curvature

/-- Curried component arrays in a basis indexed by `ι`. -/
abbrev FourArray (ι : Type*) := ι → ι → ι → ι → ℝ

/-- The two pairs are separately alternating. -/
structure PairSkew {ι : Type*} (R : FourArray ι) : Prop where
  first : ∀ i j k l, R i j k l = -R j i k l
  second : ∀ i j k l, R i j k l = -R i j l k

/-- The symmetries used for the spatial curvature array. -/
structure PairSymm {ι : Type*} (R : FourArray ι) : Prop extends PairSkew R where
  exchange : ∀ i j k l, R i j k l = R k l i j

namespace PairSkew

variable {ι : Type*} {R S : FourArray ι}

theorem first_diag (h : PairSkew R) (i k l : ι) : R i i k l = 0 := by
  linarith only [h.first i i k l]

theorem second_diag (h : PairSkew R) (i j k : ι) : R i j k k = 0 := by
  linarith only [h.second i j k k]

theorem reverse (h : PairSkew R) (i j k l : ι) : R i j k l = R j i l k := by
  rw [h.first, h.second j i, neg_neg]

theorem sub (h : PairSkew R) (g : PairSkew S) : PairSkew (R - S) where
  first i j k l := by
    change R i j k l - S i j k l = -(R j i k l - S j i k l)
    rw [h.first, g.first]
    ring
  second i j k l := by
    change R i j k l - S i j k l = -(R i j l k - S i j l k)
    rw [h.second, g.second]
    ring

end PairSkew

/-- Block indices `0,1,2` stand for spatial directions `1,2,3`. -/
abbrev Spatial := Fin 3

abbrev Block := Matrix Spatial Spatial ℝ

/-- The first member of the oriented spatial pair complementary to `i`. -/
def barL (i : Spatial) : Spatial := i + 1

/-- The second member of the oriented spatial pair complementary to `i`. -/
def barR (i : Spatial) : Spatial := i + 2

/-- It suffices to check a skew function on the three complementary pairs. -/
theorem spatial_pair_zero (f : Spatial → Spatial → ℝ)
    (skew : ∀ i j, f i j = -f j i) (h : ∀ i, f (barL i) (barR i) = 0)
    (i j : Spatial) : f i j = 0 := by
  have cases' : ∀ a b : Spatial, a = b ∨
      ∃ k, (a = barL k ∧ b = barR k) ∨ (a = barR k ∧ b = barL k) := by decide
  rcases cases' i j with rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · linarith only [skew i i]
  · exact h k
  · rw [skew, h, neg_zero]

/-- Spatial Ricci contraction in an orthonormal basis. -/
def spatialRicci (R : FourArray Spatial) : Block :=
  Matrix.of fun j l => ∑ i, R i j i l

theorem spatialRicci_symm {R : FourArray Spatial} (h : PairSymm R) :
    (spatialRicci R).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change (∑ k, R k j k i) = ∑ k, R k i k j
  exact Finset.sum_congr rfl fun k _ => h.exchange k j k i

/-- With both pair skews, zero Ricci contraction determines the zero array.
Pair exchange is redundant for this implication if all nine entries are used. -/
theorem spatial_eq_zero {R : FourArray Spatial} (h : PairSkew R)
    (hr : ∀ j l, spatialRicci R j l = 0) : R = 0 := by
  have sums (i j : Spatial) : R 0 i 0 j + R 1 i 1 j + R 2 i 2 j = 0 :=
    (Fin.sum_univ_three (fun k => R k i k j)).symm.trans (hr i j)
  have d₀ := sums 0 0
  have d₁ := sums 1 1
  have d₂ := sums 2 2
  have a₀₁ := sums 0 1
  have a₁₀ := sums 1 0
  have a₁₂ := sums 1 2
  have a₂₁ := sums 2 1
  have a₂₀ := sums 2 0
  have a₀₂ := sums 0 2
  simp only [h.first_diag, h.second_diag, add_zero, zero_add]
    at d₀ d₁ d₂ a₀₁ a₁₀ a₁₂ a₂₁ a₂₀ a₀₂
  rw [h.reverse 1 0 1 0] at d₀
  rw [h.reverse 2 1 2 1] at d₁
  rw [h.reverse 0 2 0 2] at d₂
  rw [h.second 2 0 2 1, neg_eq_zero] at a₀₁
  rw [h.first 2 1 2 0, neg_eq_zero] at a₁₀
  rw [h.second 0 1 0 2, neg_eq_zero] at a₁₂
  rw [h.first 0 2 0 1, neg_eq_zero] at a₂₁
  rw [h.second 1 2 1 0, neg_eq_zero] at a₂₀
  rw [h.first 1 0 1 2, neg_eq_zero] at a₀₂
  have table (i j : Spatial) : R (barL i) (barR i) (barL j) (barR j) = 0 := by
    fin_cases i <;> fin_cases j
    · change R 1 2 1 2 = 0
      linarith only [d₀, d₁, d₂]
    · exact a₁₀
    · exact a₂₀
    · exact a₀₁
    · change R 2 0 2 0 = 0
      linarith only [d₀, d₁, d₂]
    · exact a₂₁
    · exact a₀₂
    · exact a₁₂
    · change R 0 1 0 1 = 0
      linarith only [d₀, d₁, d₂]
  funext i j k l
  refine spatial_pair_zero (fun a b => R a b k l) (fun a b => h.first a b k l) ?_ i j
  intro a
  exact spatial_pair_zero _ (h.second (barL a) (barR a)) (table a) k l

/-- Spatial Kronecker delta. -/
def delta (i j : Spatial) : ℝ := if i = j then 1 else 0

/-- The three-dimensional formula using a prescribed matrix in the Ricci slots. -/
def spatialModel (r : Block) : FourArray Spatial := fun i j k l =>
  delta i k * r j l + delta j l * r i k - delta i l * r j k - delta j k * r i l -
    r.trace / 2 * (delta i k * delta j l - delta i l * delta j k)

theorem spatialModel_skew (r : Block) : PairSkew (spatialModel r) where
  first i j k l := by unfold spatialModel; ring
  second i j k l := by unfold spatialModel; ring

theorem spatialRicci_model (r : Block) : spatialRicci (spatialModel r) = r := by
  apply Matrix.ext
  intro j l
  have diag : (∑ i, r i i) = r.trace := rfl
  have cross : ∀ (f : Spatial → ℝ) (k : Spatial), (∑ i, delta i k * f i) = f k := by
    intro f k
    simp [delta, ite_mul]
  have flip (i k : Spatial) : delta i k = delta k i := by simp [delta, eq_comm]
  change (∑ i, spatialModel r i j i l) = r j l
  simp only [spatialModel, show ∀ i, delta i i = 1 from fun i => if_pos rfl,
    one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cross (fun i => r j i) l]
  simp_rw [flip j]
  rw [cross (fun i => r i l) j, cross (fun i => delta i j) l, diag]
  simp [Spatial, Finset.sum_const]
  ring

/-- **Lemma 19.6** (`st:bel:three-dim`), including symmetry of the contraction. -/
theorem three_dimensional {R : FourArray Spatial} (h : PairSymm R) :
    (spatialRicci R).IsSymm ∧ R = spatialModel (spatialRicci R) := by
  refine ⟨spatialRicci_symm h, sub_eq_zero.mp ?_⟩
  apply spatial_eq_zero (h.toPairSkew.sub (spatialModel_skew _))
  intro j l
  change (∑ i, (R i j i l - spatialModel (spatialRicci R) i j i l)) = 0
  rw [Finset.sum_sub_distrib]
  change spatialRicci R j l - spatialRicci (spatialModel (spatialRicci R)) j l = 0
  rw [spatialRicci_model, sub_self]

end Curvature
