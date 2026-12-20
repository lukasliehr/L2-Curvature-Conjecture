import Curvature.Analysis.TimeDerivative

/-!
# Time derivatives of bounded bilinear maps

Lemma 6.19 (`st:hilbert-a:leibniz`). The binomial sum is differentiated
on the actual interval. Within-derivatives agree with any continuous
family of successive norm derivatives there, by Definition 6.18.
-/

open Filter Set Finset
open scoped ContDiff

namespace Curvature.Time

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {I : Set ℝ} {x : ℝ → E} {y : ℝ → F} {r : ℕ∞}

omit [NormedSpace ℝ G] in
private theorem pascal_sum (n : ℕ) (u : ℕ → G) :
    (∑ j ∈ range (n + 1), n.choose j • (u (j + 1) + u j)) =
      ∑ j ∈ range (n + 1 + 1), (n + 1).choose j • u j := by
  simp only [smul_add, sum_add_distrib]
  rw [sum_range_succ' (fun j => (n + 1).choose j • u j) (n + 1)]
  simp only [Nat.choose_succ_succ', add_smul, sum_add_distrib, Nat.choose_zero_right, one_smul]
  rw [add_assoc, sum_range_succ (fun j => n.choose (j + 1) • u (j + 1)) n,
    sum_range_succ' (fun j => n.choose j • u j) n]
  simp

private theorem next_derivative {j : ℕ} (hs : UniqueDiffOn ℝ I)
    (hx : ContDiffOn ℝ r x I) (hj : (j : ℕ∞) < r) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (iteratedDerivWithin j x I) (iteratedDerivWithin (j + 1) x I t) I t := by
  rw [iteratedDerivWithin_succ]
  exact ((contDiffOn_iff_continuousOn_differentiableOn_deriv hs).mp hx |>.2 j hj t ht).hasDerivWithinAt

/-- All orders through `r`, with the continuous bilinear map bundled. -/
theorem iterated_bilinear (hs : UniqueDiffOn ℝ I) (b : E →L[ℝ] F →L[ℝ] G)
    (hx : ContDiffOn ℝ r x I) (hy : ContDiffOn ℝ r y I)
    (n : ℕ) (hn : (n : ℕ∞) ≤ r) :
    ∀ t ∈ I, iteratedDerivWithin n (fun u => b (x u) (y u)) I t =
      ∑ j ∈ range (n + 1), n.choose j •
        b (iteratedDerivWithin j x I t) (iteratedDerivWithin (n - j) y I t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnr : (n : ℕ∞) < r := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
    intro t ht
    let u (j : ℕ) := b (iteratedDerivWithin j x I t) (iteratedDerivWithin (n + 1 - j) y I t)
    let f (j : ℕ) (s : ℝ) :=
      b (iteratedDerivWithin j x I s) (iteratedDerivWithin (n - j) y I s)
    have step (j : ℕ) (hj : j ∈ range (n + 1)) :
        HasDerivWithinAt (f j) (u (j + 1) + u j) I t := by
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have hd := (b.hasFDerivAt.comp_hasDerivWithinAt t
        (next_derivative (j := j) hs hx ((ENat.coe_le_coe.mpr hj').trans_lt hnr) ht)).clm_apply
          (next_derivative (j := n - j) hs hy
            ((ENat.coe_le_coe.mpr (Nat.sub_le _ _)).trans_lt hnr) ht)
      unfold u
      rw [Nat.add_sub_add_right, show n + 1 - j = n - j + 1 by omega]
      exact hd
    have d := HasDerivWithinAt.fun_sum
      (A := fun j => n.choose j • f j) (A' := fun j => n.choose j • (u (j + 1) + u j))
      (u := range (n + 1)) (fun j hj => (step j hj).const_smul _)
    rw [pascal_sum] at d
    rw [iteratedDerivWithin_succ]
    exact (d.congr (ih hnr.le) (ih hnr.le t ht)).derivWithin (hs t ht)

/-- **Lemma 6.19** for a bilinear map with a stated bound. This applies to
every nondegenerate interval and to finite orders as well as infinity. -/
theorem leibniz (hI : I.OrdConnected) (hne : I.Nontrivial)
    (b : E →ₗ[ℝ] F →ₗ[ℝ] G) (c : ℝ) (hb : ∀ v w, ‖b v w‖ ≤ c * ‖v‖ * ‖w‖)
    (hx : ContDiffOn ℝ r x I) (hy : ContDiffOn ℝ r y I) :
    ContDiffOn ℝ r (fun t => b (x t) (y t)) I ∧
    ∀ n : ℕ, (n : ℕ∞) ≤ r → ∀ t ∈ I, iteratedDerivWithin n (fun u => b (x u) (y u)) I t =
      ∑ j ∈ range (n + 1), n.choose j •
        b (iteratedDerivWithin j x I t) (iteratedDerivWithin (n - j) y I t) := by
  let B := b.mkContinuous₂ c hb
  exact ⟨(B.contDiff.comp_contDiffOn hx).clm_apply hy, iterated_bilinear (uniqueDiff hI hne) B hx hy⟩

end Curvature.Time
