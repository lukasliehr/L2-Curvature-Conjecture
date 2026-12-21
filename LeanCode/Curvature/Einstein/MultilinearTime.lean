import Curvature.Analysis.TimeDerivative
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating a bounded multilinear map in time

Lemma 27.42 (`st:fm029-4:multilinear-time`). The factors may take
values in different real normed spaces. Each step in the recursion
replaces just one slot by its within-interval derivative.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} {F : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set ℝ} {a b t : ℝ} {f : ∀ i, ℝ → E i} {k : ℕ∞}

theorem multilinear_derivative (L : ContinuousMultilinearMap ℝ E F) {v : ∀ i, E i}
    (hf : ∀ i, HasDerivWithinAt (f i) (v i) J t) :
    HasDerivWithinAt (fun s => L (fun i => f i s))
      (∑ i, L (Function.update (fun j => f j t) i (v i))) J t := by
  have hd : HasDerivWithinAt (fun s i => f i s) v J t := hasDerivWithinAt_pi.mpr hf
  have hh := (L.hasFDerivAt _).comp_hasDerivWithinAt t hd
  rwa [ContinuousMultilinearMap.linearDeriv_apply] at hh

theorem multilinear_iterated (L : ContinuousMultilinearMap ℝ E F)
    (hu : UniqueDiffOn ℝ J) (hf : ∀ i, ContDiffOn ℝ k (f i) J)
    (m : ℕ) (hm : (m:ℕ∞)+1 ≤ k) (ht : t ∈ J) :
    iteratedDerivWithin (m+1) (fun s => L (fun i => f i s)) J t =
      ∑ i, iteratedDerivWithin m
        (fun s => L (Function.update (fun j => f j s) i (derivWithin (f i) J s))) J t := by
  have hk : (m:ℕ∞ω)+1 ≤ k := by exact_mod_cast hm
  have hd (i) := (hf i).derivWithin hu hk
  let G := fun i s => L (Function.update (fun j => f j s) i (derivWithin (f i) J s))
  have hs (i : ι) : ContDiffOn ℝ m (G i) J := by
    refine L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr ?_)
    intro j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact hd i
    · simp only [Function.update_of_ne h]
      exact (hf j).of_le ((le_add_of_nonneg_right zero_le_one).trans hk)
  have he : EqOn (derivWithin (fun s => L (fun i => f i s)) J) (fun s => ∑ i, G i s) J := by
    intro x hx
    have hh (i : ι) := ((hf i).of_le ((le_add_of_nonneg_left (show (0:ℕ∞ω) ≤ m by simp)).trans hk)
      |>.differentiableOn_one x hx).hasDerivWithinAt
    exact (multilinear_derivative L hh).derivWithin (hu _ hx)
  rw [iteratedDerivWithin_succ',(iteratedDerivWithin_congr he) ht]
  exact iteratedDerivWithin_fun_sum (f := G) ht hu (fun i _ => hs i t ht)

/-- The given product bound supplies continuity of L. The recursion
covers every order through k, including all finite orders if k = ∞. -/
theorem multilinear_time (hab : a < b) (L : MultilinearMap ℝ E F)
    {C : ℝ} (_hC : 0 ≤ C) (hL : ∀ x, ‖L x‖ ≤ C * ∏ i, ‖x i‖)
    (hf : ∀ i, ContDiffOn ℝ k (f i) (Icc a b)) :
    ContDiffOn ℝ k (fun s => L (fun i => f i s)) (Icc a b) ∧
    ∀ m : ℕ, (m:ℕ∞)+1 ≤ k → ∀ t ∈ Icc a b,
      iteratedDerivWithin (m+1) (fun s => L (fun i => f i s)) (Icc a b) t =
        ∑ i, iteratedDerivWithin m
          (fun s => L (Function.update (fun j => f j s) i (derivWithin (f i) (Icc a b) s)))
          (Icc a b) t :=
  ⟨(L.mkContinuous C hL).contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf),
    fun m hm _ ht => multilinear_iterated (L.mkContinuous C hL) (uniqueDiffOn_Icc hab) hf m hm ht⟩

end Curvature.Einstein
