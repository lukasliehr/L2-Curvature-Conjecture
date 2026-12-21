import Curvature.Registration.Prefix.Induction.Absorb

/-!
# A uniform endpoint inequality for the family energy

Lemma 130.18, Steps 1 and 2. Only the highest budget multiplies
a zeroth flux. Its contribution keeps the earlier physical zeroth
norm, which will make absorption possible without a positive lower
bound on the data. The coefficient below is independent of the family.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Induction
open Sequence (ellTwo square_sum)

variable {ι : Type*} [Countable ι]

def familyCost (C A T B P R : ℝ≥0∞) := C + 2*A*(T + (B*P + R))

theorem family_le {V Y total I D G J : ι → ℝ≥0∞}
    {Q a b a₀ η ρ C A T B P R : ℝ≥0∞}
    (hV : ellTwo V ≤ C*Q)
    (hI : ellTwo I ≤ T*a)
    (hD : ∀ i, D i ≤ B*(b+η))
    (hG : ellTwo G ≤ P*a₀)
    (hJ : ellTwo J ≤ R*Q)
    (hr : ρ ≤ 1) (ht : ∀ i, total i ≤ V i + Y i)
    (h : ∀ i, Y i ≤ 2*A * (I i + ρ * (D i * G i + J i))) :
    ellTwo total ≤ familyCost C A T B P R * (Q + a + ρ*a₀*(b+η)) := by
  let Z := Q + a + ρ*a₀*(b+η)
  have hQ : Q ≤ Z := le_self_add.trans le_self_add
  have ha : a ≤ Z := le_add_self.trans le_self_add
  have h₀ : ρ*a₀*(b+η) ≤ Z := le_add_self
  have hv := hV.trans (mul_le_mul_right hQ _)
  have hi := hI.trans (mul_le_mul_right ha _)
  have hj : ρ * ellTwo J ≤ R*Z :=
    (mul_le_of_le_one_left zero_le hr).trans (hJ.trans (mul_le_mul_right hQ _))
  have hg : ρ * ellTwo (fun i => D i * G i) ≤ B*P*Z := by
    refine le_trans (mul_le_mul_right ((ell_product hD G).trans (mul_le_mul_right hG _)) _) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_right h₀ (B*P))
  have hp := square_sum (a := fun i => D i * G i) (b := J)
    (c := fun i => D i * G i + J i) (fun _ => le_rfl)
  have hs : ellTwo (fun i => ρ * (D i * G i + J i)) ≤ (B*P + R) * Z := by
    rw [ell_scale,add_mul]
    refine (mul_le_mul_right hp _).trans ?_
    rw [mul_add]
    exact add_le_add hg hj
  refine (square_sum ht).trans (add_le_add hv ((ell_mono h).trans ?_) |>.trans_eq
    (add_mul C (2*A*(T+(B*P+R))) Z).symm)
  rw [ell_scale,mul_assoc (2*A),add_mul]
  exact mul_le_mul_right ((square_sum (a := I) (b := fun i => ρ * (D i * G i + J i))
    (fun _ => le_rfl)).trans (add_le_add hi hs)) _

omit [Countable ι] in
theorem lower_total {W : ℕ → ι → ℝ≥0∞} {j : ℕ} (hj : 1 ≤ j)
    (i : ι) :
    (∑ p ∈ Finset.Icc 1 j, W p i) =
      (∑ p ∈ Finset.Icc 1 (j-1), W p i) + W j i := by
  have he : Finset.Icc 1 j = insert j (Finset.Icc 1 (j-1)) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),add_comm]

end Curvature.Registration.Prefix.Induction
