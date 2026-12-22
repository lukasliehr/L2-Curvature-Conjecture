import Curvature.Connection.Equations.Frame
import Curvature.Connection.Setting.Basic

/-!
# Divergences of one-forms and two-forms in an adapted frame

The conservation law in Lemma `st:connection:current-lemma`. We raise the
indices of an alternating array. Its double divergence is then the pairing
with one operator depending on two frame indices. The frame brackets and the
symmetry of the Ricci trace say exactly that this operator is symmetric.
-/

noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- Component of the covariant derivative of a one-form, direction first. -/
def dOne (w : Fin 4 → B) (μ ν : Fin 4) : B := E.D μ (w ν) - ∑ l, E.A μ l ν * w l

/-- Lorentzian divergence of a one-form given by its frame components. -/
def ddiv (w : Fin 4 → B) : B := ∑ μ, sign μ • E.dOne w μ μ

/-- Lorentzian divergence of a two-form in its first slot. -/
def dtwo (h : Fin 4 → Fin 4 → B) (ν : Fin 4) : B :=
  ∑ μ, sign μ • (E.D μ (h μ ν) - ∑ l, E.A μ l μ * h l ν - ∑ l, E.A μ l ν * h μ l)

theorem lower_skew (μ i j : Fin 4) : sign i • E.A μ i j = -(sign j • E.A μ j i) := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [E.diag]
  · simp [E.boost]
  · simp [E.boost]
  · simp [E.rot μ i j]

theorem raise_skew (μ i j : Fin 4) : sign j • E.A μ i j = -(sign i • E.A μ j i) := by
  have h := congrArg (fun x => (sign i * sign j) • x) (E.lower_skew μ i j)
  simp only [smul_neg, smul_smul] at h
  rw [show sign i * sign j * sign i = sign j * (sign i * sign i) by ring,
    show sign i * sign j * sign j = sign i * (sign j * sign j) by ring, sign_mul, sign_mul,
    mul_one, mul_one] at h
  exact h

theorem ddiv_upper (w : Fin 4 → B) :
    E.ddiv w = ∑ ν, (E.D ν (sign ν • w ν) + E.c ν * (sign ν • w ν)) := by
  have hs : ∑ μ, ∑ l, sign μ • (E.A μ l μ * w l) = -∑ l, E.c l * (sign l • w l) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [c, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_mul_assoc, E.raise_skew, neg_mul, smul_mul_assoc, mul_smul_comm]
  simp only [ddiv, dOne, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, hs, sub_neg_eq_add,
    Finset.sum_add_distrib, Derivation.map_smul]

theorem dtwo_upper (h : Fin 4 → Fin 4 → B) (ν : Fin 4) :
    sign ν • E.dtwo h ν = ∑ μ, (E.D μ (sign μ • sign ν • h μ ν) +
      E.c μ * (sign μ • sign ν • h μ ν)) + ∑ μ, ∑ l, E.A μ ν l * (sign μ • sign l • h μ l) := by
  have h1 : ∑ μ, sign ν • sign μ • ∑ l, E.A μ l μ * h l ν =
      -∑ l, E.c l * (sign l • sign ν • h l ν) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [c, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_mul_assoc, E.raise_skew, neg_mul, smul_neg, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, smul_comm (sign ν)]
  have h2 : ∑ μ, sign ν • sign μ • ∑ l, E.A μ l ν * h μ l =
      -∑ μ, ∑ l, E.A μ ν l * (sign μ • sign l • h μ l) := by
    simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm (sign ν), ← smul_mul_assoc (sign ν), E.raise_skew, neg_mul, smul_neg,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  simp only [dtwo, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib] at h1 h2 ⊢
  rw [h1, h2, sub_neg_eq_add, sub_neg_eq_add, Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun μ _ => by
    rw [Derivation.map_smul, Derivation.map_smul, smul_comm]

/-- A symmetric family of additive operators annihilates alternating arrays. -/
theorem alternating_sum {ι : Type*} [Fintype ι] (Φ : ι → ι → B → B) (h : ι → ι → B)
    (hΦ : ∀ i j x, Φ i j x = Φ j i x) (hn : ∀ i j x, Φ i j (-x) = -Φ i j x)
    (hh : ∀ i j, h i j = -h j i) : ∑ i, ∑ j, Φ i j (h i j) = 0 := by
  refine skew_zero ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hh j i, hn, hΦ]

/-- The double divergence of an alternating two-form vanishes. The only
curvature input is the symmetry of the Ricci trace. -/
theorem conservation (h : Fin 4 → Fin 4 → B) (hh : ∀ μ ν, h μ ν = -h ν μ) :
    E.ddiv (E.dtwo h) = 0 := by
  let u (μ ν : Fin 4) : B := sign μ • sign ν • h μ ν
  have hu (μ ν : Fin 4) : u μ ν = -u ν μ := by
    simp only [u]
    rw [hh μ ν, smul_neg, smul_neg, smul_comm]
  let Φ (μ ν : Fin 4) (x : B) : B := E.D ν (E.D μ x) + E.c μ * E.D ν x + E.c ν * E.D μ x +
    E.c ν * E.c μ * x + (∑ l, E.A μ l ν * E.D l x) +
      (E.D ν (E.c μ) + ∑ l, (E.D l (E.A μ l ν) + E.c l * E.A μ l ν)) * x
  have hΦ (μ ν : Fin 4) (x : B) : Φ μ ν x = Φ ν μ x := by
    have hb := E.bracket μ ν x
    simp only [sub_mul, Finset.sum_sub_distrib] at hb
    simp only [Φ]
    rw [E.ricci_skew μ ν]
    linear_combination -hb
  have hz := alternating_sum Φ u hΦ (fun i j x => by
    simp only [Φ, map_neg, mul_neg, Finset.sum_neg_distrib]; ring) hu
  let G (ν μ l : Fin 4) : B := E.A μ ν l * E.D ν (u μ l) +
    (E.D ν (E.A μ ν l) + E.c ν * E.A μ ν l) * u μ l
  have hG : ∑ ν, ∑ μ, ∑ l, G ν μ l = ∑ μ, ∑ ν, ∑ l, G l μ ν := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  let K (ν μ : Fin 4) : B := E.D ν (E.D μ (u μ ν)) + E.c μ * E.D ν (u μ ν) +
    E.c ν * E.D μ (u μ ν) + E.c ν * E.c μ * u μ ν + E.D ν (E.c μ) * u μ ν
  have hl : E.ddiv (E.dtwo h) = (∑ ν, ∑ μ, K ν μ) + ∑ ν, ∑ μ, ∑ l, G ν μ l := by
    rw [E.ddiv_upper, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [E.dtwo_upper]
    simp only [map_add, map_sum, der_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Finset.sum_add_distrib, G, K, u, add_mul, mul_assoc]
    ring
  have hr : ∑ i, ∑ j, Φ i j (u i j) = (∑ μ, ∑ ν, K ν μ) + ∑ μ, ∑ ν, ∑ l, G l μ ν := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Finset.sum_add_distrib, Φ, G, K, add_mul, Finset.sum_mul]
    ring
  rw [hl, hG, Finset.sum_comm, ← hr, hz]

end Curvature.Connection.FrameAlgebra
