import Curvature.Parabolic.Interior.Mixed.Array
import Curvature.Parabolic.Interior.Mixed.Pointwise

/-!
# Verification of the buffer hypotheses on an ordered derivative

For `st:fd023-1:local-mixed`, the drift and the nonlinear flag are
both zero in the auxiliary estimate. The two operator tests retain
the exact same unknown gradient and Hessian. The enlarged constant
is fixed without using the solution or the location of the cylinder.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed

def bufferCost (m n : ℕ) (B C : ℝ) :=
  max 1 (max (count m * C) (max (count m * (cost n B * C)) (2 * (count m * (cost n B * C)))))

namespace Problem
variable {R M B r C : ℝ} {n m : ℕ} (p : Problem R M B n) {x : Event}

def Spatial (r : ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ x ∈ Q p.z r, ∀ k : List (Fin 2), k.length ≤ m → |jet (spatial k) p.u x| ≤ C * p.η

theorem Spatial.mono {p : Problem R M B n} {s C' : ℝ} (h : p.Spatial r m C)
    (hs : 0 ≤ s) (hr : s ≤ r) (hc : C ≤ C') : p.Spatial s m C' :=
  fun x hx k hk => (h x (Interior.subset _ hs hr hx) k hk).trans
    (mul_le_mul_of_nonneg_right hc p.pos.le)

theorem spatial_value (hs : p.Spatial r m C) (hx : x ∈ Q p.z r) :
    ‖p.array m x‖ ≤ count m * (C * p.η) :=
  norm_le _ fun a => hs _ hx (List.ofFn a) (by simp)

theorem known_one (hs : p.Spatial r m C) (hx : x ∈ Q p.z r) (ho : x ∈ p.Ω)
    (hc : 1 ≤ C) (a : Indices m) :
    p.Known x (row a) 1 (C * (p.η + ‖D (p.array m) x‖)) := by
  intro k hk ht
  obtain ⟨l,rfl⟩ := spatial_iff k (Nat.eq_zero_of_le_zero (ht.trans_eq (row_clocks a)))
  rw [row_length,length_spatial] at hk
  by_cases hl : l.length ≤ m
  · exact (hs _ hx l hl).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg _)) (zero_le_one.trans hc))
  exact (p.entry_one ho l (by omega : l.length = m+1)).trans
    ((le_add_of_nonneg_left p.pos.le).trans (le_mul_of_one_le_left
      (add_nonneg p.pos.le (norm_nonneg _)) hc))

theorem known_two (hs : p.Spatial r m C) (hx : x ∈ Q p.z r) (ho : x ∈ p.Ω)
    (hc : 1 ≤ C) (a : Indices m) (i : Fin 2) :
    p.Known x (some i :: row a) 1
      (C * (‖D (D (p.array m)) x‖ + p.η + ‖D (p.array m) x‖)) := by
  intro k hk ht
  rw [clocks_cons,row_clocks] at ht
  obtain ⟨l,rfl⟩ := spatial_iff k (Nat.eq_zero_of_le_zero ht)
  rw [List.length_cons,row_length,length_spatial] at hk
  by_cases hl : l.length ≤ m + 1
  · refine (p.known_one hs hx ho hc a (spatial l) (by simpa) (by simp)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left (norm_nonneg _))
      le_rfl) (zero_le_one.trans hc)
  refine (p.entry_two ho l (by omega : l.length = m+2)).trans ?_
  have hη := p.pos
  exact ((le_add_of_nonneg_right hη.le).trans (le_add_of_nonneg_right (norm_nonneg _))).trans
    (le_mul_of_one_le_left (by positivity) hc)

theorem test (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ B) (hc : 1 ≤ C)
    (hm : m+1 ≤ n) (hs : p.Spatial r m C) :
    Test p.z r (bufferCost m n B C) p.η 0 (p.array m) p.A 0 := by
  have hi := Interior.subset p.z hr.le hrR
  have hK : 1 ≤ bufferCost m n B C := le_max_left _ _
  have h₀ : count m * C ≤ bufferCost m n B C := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : count m * (cost n B * C) ≤ bufferCost m n B C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₂ : 2 * (count m * (cost n B * C)) ≤ bufferCost m n B C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hη := p.pos.le
  refine ⟨p.pos,p.small,Or.inl rfl,⟨p.Ω,p.opened,hi.trans p.inside,
    p.array_smooth m,p.matrix,contDiffOn_const⟩,fun y hy => p.elliptic y (hi hy),?_,?_,?_,?_⟩
  · intro y _
    rw [Pi.zero_apply,norm_zero]
    exact mul_nonneg (zero_le_one.trans hK) (by positivity)
  · intro y hy
    refine (p.spatial_value hs hy).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₀ hη
  · intro y hy
    have hu := p.inside (hi hy)
    let T := p.η + ‖D (p.array m) y‖
    have ht : p.η ≤ T := le_add_of_nonneg_right (norm_nonneg _)
    have hT := hη.trans ht
    have hh (a : Indices m) : ‖L p.A 0 (p.array m) y a‖ ≤ cost n B * (C*T) := by
      rw [p.L_entry hu,Real.norm_eq_abs]
      exact p.spatial_rhs hb (by rw [row_length]; omega) (hi hy)
        (ht.trans (le_mul_of_one_le_left hT hc)) (p.known_one hs hy hu hc a)
    refine (norm_le _ hh).trans ?_
    change count m * (cost n B * (C*T)) ≤ _ * T
    rw [← mul_assoc (cost n B),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ hT
  · intro y hy
    simp only [zero_mul,add_zero,one_mul]
    have hu := p.inside (hi hy)
    let T := ‖D (D (p.array m)) y‖ + p.η + ‖D (p.array m) y‖
    have ht : p.η ≤ T := (le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
    have hT := hη.trans ht
    have hh (i : Fin 2) (a : Indices m) : ‖L p.A 0 (D (p.array m)) y i a‖ ≤ cost n B * (C*T) := by
      rw [p.LD_entry hu,Real.norm_eq_abs]
      exact p.spatial_rhs hb (by rw [List.length_cons,row_length]; exact hm) (hi hy)
        (ht.trans (le_mul_of_one_le_left hT hc)) (p.known_two hs hy hu hc a i)
    have he (i : Fin 2) : ‖L p.A 0 (D (p.array m)) y i‖ ≤ count m * (cost n B * (C*T)) :=
      norm_le _ (hh i)
    refine (norm_le _ he).trans ?_
    rw [Fintype.card_fin,Nat.cast_ofNat,← mul_assoc (cost n B),← mul_assoc (count m),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ hT

end Problem
end Curvature.Parabolic.Interior.Mixed
