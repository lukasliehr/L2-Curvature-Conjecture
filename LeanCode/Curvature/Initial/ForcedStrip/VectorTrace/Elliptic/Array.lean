import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Comparing a symmetric array with a differentiated tensor

In Proposition 49.20 (`st:initial-angular:vector-trace-prop`), symmetry is
available on the ordinary second partials R. Their difference from J
therefore controls the commutator in J. The coefficient error on R
carries the small factor from the inverse metric.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Parabolic.Graph (Ambient)
open RicciCoordinates (Mat form)

abbrev Block := Fin 2 → Fin 2 → Ambient

def total (A : Block) := ∑ i, ∑ j, ‖A i j‖

theorem total_nonneg (A : Block) : 0 ≤ total A := by unfold total; positivity

theorem entry_total (A : Block) (i j : Fin 2) : ‖A i j‖ ≤ total A :=
  (Finset.single_le_sum (f := fun b => ‖A i b‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))

theorem total_bound (R J : Block) : total J ≤ total R + total (R - J) := by
  rw [total,total,total,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev,add_comm]
  exact norm_le_norm_sub_add _ _

private theorem commutator (R J : Block) (hr : ∀ i j, R i j = R j i) (i j : Fin 2) :
    ‖J i j - J j i‖ ≤ 2 * total (R - J) := by
  have he : J i j - J j i = (R-J) j i - (R-J) i j := by
    simp only [Pi.sub_apply,hr j i]
    abel
  rw [he,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (entry_total ..) (entry_total ..))

def weighted (G : Mat 2) (J : Block) := ∑ i, ∑ j, G i j • J i j

private theorem weighted_bound (G : Mat 2) {c : ℝ} (hc : ∀ i j, |G i j| ≤ c)
    (J : Block) : ‖weighted G J‖ ≤ c * total J := by
  rw [weighted,total,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc i j) (norm_nonneg _)

private theorem diagonal (G : Mat 2) {ρ : ℝ}
    (hG : ∀ i j, |G i j| ≤ 4) (hd : ∀ i j, |G i j - (1 : Mat 2) i j| ≤ 4 * ρ)
    (R J : Block) :
    ‖∑ i, R i i‖ ≤ ‖weighted G J‖ + 4 * total (R-J) + 4 * ρ * total R := by
  have he : ∑ i, R i i = weighted G J + weighted G (R-J) - weighted (G-1) R := by
    simp only [weighted,Pi.sub_apply,smul_sub,Matrix.sub_apply,sub_smul,
      Finset.sum_sub_distrib]
    simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
      ↓reduceIte]
    abel
  rw [he]
  exact (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add le_rfl (weighted_bound G hG _))) (weighted_bound (G-1) hd _))

private theorem scalar_sum (G : Mat 2) (hG : ∀ i j, |G i j| ≤ 4)
    {c : ℝ} (f : Fin 2 → Fin 2 → ℝ) (hf : ∀ i j, |f i j| ≤ c) :
    |∑ i, ∑ j, G i j * f i j| ≤ 16 * c := by
  calc
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, 4 * c := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_mul (hG i j) (hf i j) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

/-- The two trace identities are tested only on the indicated three vectors. -/
theorem planar_array (g : Mat 3) (N : Ambient) (X : Fin 2 → Ambient)
    (G : Mat 2) (R J : Block) (M : Fin 2 → Ambient) (d : Fin 2 → ℝ) {a b ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hG : ∀ i j, |G i j| ≤ 4) (hd : ∀ i j, |G i j - (1 : Mat 2) i j| ≤ 4 * ρ)
    (hr : ∀ i j, R i j = R j i)
    (hX : ∀ Z i, |form g Z (X i)| ≤ 4 * ‖Z‖)
    (ht : ∀ (Z : Ambient) (c : ℝ), (∀ i, |form g Z (X i)| ≤ c) →
      |form g Z N| ≤ c → ‖Z‖ ≤ 18 * c)
    (hA : ∀ i, |d i| ≤ 2 * a) (hB : ∀ i, |form g (M i) N| ≤ 2 * b)
    (hC : ∀ i j, |form g (M i) (X j)| ≤ 4 * b)
    (hZ : form g (weighted G J) N = ∑ i, ∑ j, G i j * form g (M i) (X j))
    (hY : ∀ k, form g (weighted G J) (X k) = d k - form g (M k) N +
      ∑ i, ∑ j, G i j * form g (J i k - J k i) (X j)) :
    ‖∑ i, R i i‖ ≤ 4096 * (a + b + total (R-J) + ρ * total R) := by
  have he := total_nonneg (R-J)
  have hz : ‖weighted G J‖ ≤ 18 * (2*a + 64*b + 128 * total (R-J)) := by
    apply ht
    · intro k
      rw [hY]
      have h := scalar_sum G hG (c := 4 * (2 * total (R-J)))
        (fun i j => form g (J i k - J k i) (X j)) fun i j =>
          (hX _ _).trans (mul_le_mul_of_nonneg_left (commutator R J hr i k) (by norm_num))
      refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
        (add_le_add (hA k) (hB k))) h).trans ?_)
      linarith
    · rw [hZ]
      exact (scalar_sum G hG _ hC).trans (by linarith)
  refine (diagonal G hG hd R J).trans ?_
  linarith only [hz,ha,hb,he,mul_nonneg hρ (total_nonneg R)]

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
