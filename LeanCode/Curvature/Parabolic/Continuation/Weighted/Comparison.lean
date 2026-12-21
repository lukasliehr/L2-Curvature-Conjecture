import Curvature.Parabolic.Continuation.Weighted.Basic

/-!
# Uniform rapid decay of the incoming remainder

The single unweighted bound supplied on the compact parameter set
gives one uniform amplitude for all the exterior comparisons of
`sc:paracont:weighted`.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Weighted

open Pointwise (Point strip)
open Graph (Plane)
open Weight (power bracket)

theorem power_cancel (q : ℝ) (x : Plane) : power q x * power (-q) x = 1 := by
  rw [power,power,← Real.rpow_add (Weight.pos _),add_neg_cancel,Real.rpow_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b R : ℝ} {P : Set E} {r : Point E → ℝ}

theorem Incoming.rapid (h : Incoming a b R P r) : Decay.Rapid a b P r := by
  intro K hk hK N hN
  obtain ⟨M,hM,hB⟩ := h.bounded K hk hK 0 Fin.elim0
  have ha := amplitude_nonneg R N hM
  refine ⟨amplitude R N M * Real.exp (Barrier.C 1 N * (b-a)),
    mul_nonneg ha (Real.exp_pos _).le,?_⟩
  rintro ⟨p,t,y⟩ ⟨hp,ht,_⟩
  obtain ⟨g,k,lo,hi,hd,u,hu⟩ := h.solution p (hK hp)
  have he (s : ℝ) (hs : s ∈ Icc a b) (x : Plane) : r (p,s,x) = u.r (s,x) :=
    hu (show (s,x) ∈ Graph.strip (Icc a b) from ⟨hs,mem_univ _⟩)
  have h₀ (x : Plane) : u.r (a,x) = 0 :=
    (he a (left_mem_Icc.mpr h.lt.le) x).symm.trans (h.zero p (hK hp) x)
  have hb (s : ℝ) (hs : s ∈ Icc a b) (x : Plane) : |u.r (s,x)| ≤ M := by
    rw [← he s hs x]
    exact hB (p,s,x) ⟨hp,hs,mem_univ _⟩
  have hh := (barrier_data h.lt hd u hN hM h₀ hb).comparison ht y
  have hC := Barrier.C_pos (K := 1) le_rfl N
  rw [he t ht y,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hh (Weight.power_pos _ _).le).trans ?_
  rw [mul_left_comm,power_cancel,mul_one]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t-a ≤ b-a) hC.le)) ha

end Curvature.Parabolic.Continuation.Weighted
