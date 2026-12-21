import Curvature.Registration.Prefix.Induction.Sums

/-!
# Products of strictly lower orders on one registered family

Lemma 130.18 (`st:fd195-2:induction`), Step 2. The indices of the
reference factor and the physical factor always add to j. In
particular, the additive offset in a budget is never summed without
a physical factor on the same patch.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Induction
open Sequence (ellTwo square_sum)

variable {ι : Type*}

def rest (j : ℕ) (D Y G : ℕ → ι → ℝ≥0∞) (i : ι) :=
  (∑ a ∈ Finset.range (j-1), D (j-1-a) i * Y (a+1) i) +
    ∑ a ∈ Finset.range (j-2), D (j-1-a) i * G (a+1) i

def fluxCost (j : ℕ) (K C F : ℝ≥0∞) := F * (C + j * (C * C * K))

def restCost (j : ℕ) (K C F B : ℝ≥0∞) :=
  j * (B * C * (K+1)) + j * (B * fluxCost j K C F * (K+1))

structure Lower (j : ℕ) (Q : ℕ → ℝ≥0∞) (D Y G : ℕ → ι → ℝ≥0∞)
    (K C F B : ℝ≥0∞) : Prop where
  product : ∀ a b, a+b ≤ j → Q a * Q b ≤ K * Q (a+b)
  mono : ∀ p, p ≤ j → Q p ≤ Q j
  energy : ∀ p, 1 ≤ p → p < j → ellTwo (Y p) ≤ C * Q p
  budget : ∀ p, 1 ≤ p → p < j → ∀ i, D p i ≤ B * (Q p + 1)
  flux : ∀ p, 1 ≤ p → p < j → ∀ i,
    G p i ≤ F * (Y p i + ∑ d ∈ Finset.range (p-1), Y (d+1) i * Y (p-1-d) i)

variable [Countable ι] {j p : ℕ} {Q : ℕ → ℝ≥0∞} {D Y G : ℕ → ι → ℝ≥0∞}
    {K C F B : ℝ≥0∞}

theorem ell_sum_range {n : ℕ} (hn : n ≤ j) (f : ℕ → ι → ℝ≥0∞) {L : ℝ≥0∞}
    (h : ∀ a < n, ellTwo (f a) ≤ L) :
    ellTwo (fun i => ∑ a ∈ Finset.range n, f a i) ≤ (j:ℝ≥0∞) * L := by
  refine (ell_finite_sum _ _).trans ((Finset.sum_le_sum
    (fun a ha => h a (Finset.mem_range.mp ha))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hn) _

namespace Lower
variable (h : Lower j Q D Y G K C F B)
include h

theorem flux_le (hp : 1 ≤ p) (hj : p < j) : ellTwo (G p) ≤ fluxCost j K C F * Q p := by
  have hh (d) (hd : d < p-1) :
      ellTwo (fun i => Y (d+1) i * Y (p-1-d) i) ≤ C*C*K * Q p := by
    refine (ell_diagonal _ _).trans ((mul_le_mul' (h.energy _ (by omega) (by omega))
      (h.energy _ (by omega) (by omega))).trans ?_)
    rw [mul_mul_mul_comm,mul_assoc (C*C)]
    have hi := h.product (d+1) (p-1-d) (by omega)
    rw [show d+1+(p-1-d) = p by omega] at hi
    exact mul_le_mul_right hi _
  refine (ell_mono (h.flux p hp hj)).trans ?_
  rw [ell_scale,fluxCost,mul_assoc]
  apply mul_le_mul_right
  rw [add_mul,mul_assoc (j:ℝ≥0∞)]
  exact (square_sum (a := Y p)
    (b := fun i => ∑ d ∈ Finset.range (p-1), Y (d+1) i * Y (p-1-d) i)
    (fun _ => le_rfl)).trans (add_le_add (h.energy p hp hj)
      (ell_sum_range (n := p-1) (by omega) _ hh))

omit [Countable ι] in
theorem pair_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (he : a+b = j)
    {Z : ι → ℝ≥0∞} {L : ℝ≥0∞} (hz : ellTwo Z ≤ L * Q b) :
    ellTwo (fun i => D a i * Z i) ≤ B * L * (K+1) * Q j := by
  have hi := h.product a b he.le
  rw [he] at hi
  refine (ell_product (h.budget a ha (by omega)) Z).trans
    ((mul_le_mul_right hz _).trans ?_)
  rw [mul_mul_mul_comm,mul_assoc (B*L),add_mul,one_mul,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add hi (h.mono b (by omega))) _

theorem rest_le : ellTwo (rest j D Y G) ≤ restCost j K C F B * Q j := by
  unfold rest restCost
  rw [add_mul,mul_assoc (j:ℝ≥0∞),mul_assoc (j:ℝ≥0∞)]
  refine (square_sum (a := fun i => ∑ a ∈ Finset.range (j-1), D (j-1-a) i * Y (a+1) i)
    (b := fun i => ∑ a ∈ Finset.range (j-2), D (j-1-a) i * G (a+1) i)
    (fun _ => le_rfl)).trans (add_le_add ?_ ?_)
  · refine ell_sum_range (n := j-1) (by omega) _ fun a ha => ?_
    exact h.pair_le (by omega) (by omega) (by omega) (h.energy (a+1) (by omega) (by omega))
  · refine ell_sum_range (n := j-2) (by omega) _ fun a ha => ?_
    exact h.pair_le (by omega) (by omega) (by omega) (h.flux_le (by omega) (by omega))

end Lower
end Curvature.Registration.Prefix.Induction
