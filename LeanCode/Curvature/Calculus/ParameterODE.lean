import Curvature.Calculus.ParameterODE.Rescale
import Curvature.Calculus.ParameterODE.Series
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Smooth solutions of a linear system with a parameter

Lemma 40.15 (`st:fm043-1:parameter-ode`). The fundamental matrix is the
sum of ordered iterated integrals with initial value the identity.
On a singleton the conclusion requires just this value and the initial
vector. All time derivatives on a nondegenerate interval are taken within it.
-/

open Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ParameterODE

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {a b : ℝ} {d n : ℕ} {U : Set (Vec d)} {M : ℝ × Vec d → Mat n}

def action : Mat n →L[ℝ] Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).toAlgEquiv.toLinearMap

theorem action_apply (A : Mat n) (v : Vec n) :
    (action A v).ofLp = A *ᵥ v.ofLp := rfl

theorem action_mul (A B : Mat n) (v : Vec n) :
    action (A * B) v = action A (action B v) :=
  DFunLike.congr_fun (map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) A B) v

theorem action_one (v : Vec n) : action 1 v = v :=
  DFunLike.congr_fun (map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n))) v

def leftCoefficient (M : ℝ × Vec d → Mat n) (z : ℝ × Vec d) : Mat n →L[ℝ] Mat n :=
  ContinuousLinearMap.mul ℝ (Mat n) (M z)

def fundamental (hab : a ≤ b) (M : ℝ × Vec d → Mat n) (z : ℝ × Vec d) : Mat n :=
  solve hab (fun t => leftCoefficient M (t,z.2)) 1 z.1

def term (hab : a ≤ b) (M : ℝ × Vec d → Mat n) (j : ℕ) (z : ℝ × Vec d) : Mat n :=
  iterated hab (fun t => leftCoefficient M (t,z.2)) 1 j z.1

theorem fundamental_initial (hab : a ≤ b) (M : ℝ × Vec d → Mat n) (x : Vec d) :
    fundamental hab M (a,x) = 1 := solve_initial hab _ _

theorem term_zero (hab : a ≤ b) (M : ℝ × Vec d → Mat n) (z : ℝ × Vec d) :
    term hab M 0 z = 1 := iterated_zero hab _ _ _

theorem fundamental_sum (hab : a ≤ b) (M : ℝ × Vec d → Mat n) {t : ℝ}
    (ht : t ∈ Icc a b) (x : Vec d) :
    HasSum (fun j => term hab M j (t,x)) (fundamental hab M (t,x)) :=
  solve_hasSum hab _ _ ht

theorem leftCoefficient_smooth (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (leftCoefficient M) (Icc a b ×ˢ U) :=
  (ContinuousLinearMap.mul ℝ (Mat n)).contDiff.comp_contDiffOn hm

theorem term_succ (hab : a ≤ b) (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U))
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {x : Vec d} (hx : x ∈ U) :
    term hab M (j+1) (t,x) = ∫ s in a..t, M (s,x) * term hab M j (s,x) :=
  iterated_succ hab (time_continuous (leftCoefficient_smooth hm).continuousOn hx) 1 j ht

theorem fundamental_smooth (hab : a ≤ b) (hu : IsOpen U)
    (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (fundamental hab M) (Icc a b ×ˢ U) := by
  rcases hab.eq_or_lt with he | h
  · subst b
    refine (contDiffOn_const (c := (1 : Mat n))).congr ?_
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact fundamental_initial _ _ _
  exact solve_smooth h hu (leftCoefficient_smooth hm) 1

theorem fundamental_derivative (hab : a ≤ b) (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U))
    {x : Vec d} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => fundamental hab M (s,x))
      (M (t,x) * fundamental hab M (t,x)) (Icc a b) t :=
  solve_derivative hab (time_continuous (leftCoefficient_smooth hm).continuousOn hx) 1 t ht

def solution (hab : a ≤ b) (M : ℝ × Vec d → Mat n) (v : Vec d → Vec n)
    (z : ℝ × Vec d) : Vec n := action (fundamental hab M z) (v z.2)

theorem solution_initial (hab : a ≤ b) (M : ℝ × Vec d → Mat n) (v : Vec d → Vec n) (x : Vec d) :
    solution hab M v (a,x) = v x := by rw [solution, fundamental_initial, action_one]

theorem solution_derivative (hab : a ≤ b) (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U))
    (v : Vec d → Vec n) {x : Vec d} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => solution hab M v (s,x))
      (action (M (t,x)) (solution hab M v (t,x))) (Icc a b) t := by
  let L : Mat n →L[ℝ] Vec n := (ContinuousLinearMap.apply ℝ (Vec n) (v x)).comp action
  have he := L.hasFDerivAt.comp_hasDerivWithinAt t (fundamental_derivative hab hm hx ht)
  rw [← show L (M (t,x) * fundamental hab M (t,x)) =
    action (M (t,x)) (solution hab M v (t,x)) from action_mul _ _ _]
  exact he

/-- The asserted solution and uniqueness among total representatives on
the actual strip. The derivative premise on a singleton is empty. -/
theorem parameter_ode (hab : a ≤ b) (hu : IsOpen U)
    (hm : ContDiffOn ℝ ∞ M (Icc a b ×ˢ U)) {v : Vec d → Vec n} (hv : ContDiffOn ℝ ∞ v U) :
    let u := solution hab M v
    ContDiffOn ℝ ∞ u (Icc a b ×ˢ U) ∧ (∀ x ∈ U, u (a,x) = v x) ∧
    (a < b → ∀ x ∈ U, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => u (s,x))
      (action (M (t,x)) (u (t,x))) (Icc a b) t) ∧
    (∀ x ∈ U, ∀ t ∈ Icc a b,
      HasSum (fun j => term hab M j (t,x)) (fundamental hab M (t,x))) ∧
    ∀ w : ℝ × Vec d → Vec n, (∀ x ∈ U, w (a,x) = v x) →
      (a < b → ∀ x ∈ U, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => w (s,x))
        (action (M (t,x)) (w (t,x))) (Icc a b) t) → EqOn w u (Icc a b ×ˢ U) := by
  refine ⟨(action.contDiff.comp_contDiffOn (fundamental_smooth hab hu hm)).clm_apply
    (hv.comp contDiffOn_snd (fun _ hz => hz.2)), fun x _ => solution_initial _ _ _ _,
    fun _ _ hx _ ht => solution_derivative _ hm _ hx ht,
    fun x _ _ ht => fundamental_sum _ _ ht x, ?_⟩
  rintro w hw hd ⟨t,x⟩ ⟨ht,hx⟩
  rcases hab.eq_or_lt with he | h
  · obtain rfl : t = a := le_antisymm (ht.2.trans_eq he.symm) ht.1
    exact (hw x hx).trans (solution_initial _ _ _ _).symm
  have hc : ContinuousOn (fun s => action (M (s,x))) (Icc a b) :=
    action.continuous.comp_continuousOn (hm.continuousOn.comp (f := fun s => (s,x))
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,hx⟩))
  exact (solve_unique hab hc (hw x hx) (hd h x hx) ht).trans
    (solve_unique hab hc (u := fun s => solution hab M v (s,x))
      (solution_initial _ _ _ _) (fun _ hs => solution_derivative hab hm v hx hs) ht).symm

end Curvature.ParameterODE
