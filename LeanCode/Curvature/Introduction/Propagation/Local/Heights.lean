import Curvature.Introduction.Propagation.Local.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Single graph tests on disjoint families

Lemma 1.27 (`st:fe001-1:local`), Step 3. Within a colour the
radius-three balls are disjoint. The cutoffs vanish on a neighbourhood
of every point outside these balls, so arbitrary values assigned to
a local height outside its domain never enter a derivative.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Propagation
open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
local notation "E₄" => 𝓡 4

def bump : ContDiffBump (0:X) := ⟨2,5/2,by norm_num,by norm_num⟩

theorem bump_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ bump x‖ ≤ D := by
  have hc : Continuous (fderiv ℝ bump) := (bump.contDiff (n := 2)).continuous_fderiv (by simp)
  have hk : HasCompactSupport (fderiv ℝ bump) := bump.hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuous hc
  exact ⟨D,(norm_nonneg _).trans (hD 0),hD⟩

structure Height (ε : ℝ) (f : X → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball 0 3)
  value : ∀ x ∈ ball (0:X) 3, |f x| ≤ ε
  slope : ∀ x ∈ ball (0:X) 3, ‖fderiv ℝ f x‖ ≤ ε

def localHeight (c : X) (f : X → ℝ) (x : X) := bump (x-c) * f (x-c)

variable {D ε : ℝ} {x c : X} {f : X → ℝ}

theorem localized_zero (hx : x ∉ ball c 3) : localHeight c f =ᶠ[𝓝 x] fun _ => 0 := by
  have hh : x ∉ closedBall c (5/2) := fun h =>
    hx (closedBall_subset_ball (by norm_num : (5:ℝ)/2 < 3) h)
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hh] with y hy
  have hv : bump.rOut ≤ dist (y-c) 0 := by
    rw [dist_zero_right,← dist_eq_norm]
    exact (lt_of_not_ge (show ¬ dist y c ≤ 5/2 from hy)).le
  rw [localHeight,bump.zero_of_le_dist hv,zero_mul]

theorem localized_smooth (hf : Height ε f) (c : X) : ContDiff ℝ 1 (localHeight c f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ ball c 3
  · have hh : x-c ∈ ball (0:X) 3 := mem_ball_zero_iff.mpr (by rwa [← dist_eq_norm])
    have hc : ContDiffAt ℝ 1 (fun y : X => y-c) x := by fun_prop
    exact (bump.contDiffAt.comp x hc).mul
      (((hf.smooth.contDiffAt (isOpen_ball.mem_nhds hh)).of_le (by simp)).comp x hc)
  · exact contDiffAt_const.congr_of_eventuallyEq (localized_zero hx)

theorem localized_bounds (hD : ∀ x, ‖fderiv ℝ bump x‖ ≤ D) (hf : Height ε f)
    (hx : x ∈ ball c 3) :
    |localHeight c f x| ≤ ε ∧ ‖fderiv ℝ (localHeight c f) x‖ ≤ (1+D)*ε := by
  have hh : x-c ∈ ball (0:X) 3 := mem_ball_zero_iff.mpr (by rwa [← dist_eq_norm])
  have hb : ‖bump (x-c)‖ ≤ 1 := (Real.norm_of_nonneg bump.nonneg).trans_le bump.le_one
  have hc : ‖f (x-c)‖ ≤ ε := (Real.norm_eq_abs _).trans_le (hf.value _ hh)
  have h₀ : 0 ≤ ε := (norm_nonneg _).trans hc
  constructor
  · rw [localHeight,← Real.norm_eq_abs,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hc
  · have h₁ : DifferentiableAt ℝ bump (x-c) :=
      (bump.contDiff (n := 1)).differentiable one_ne_zero _
    have h₂ := (hf.smooth.contDiffAt (isOpen_ball.mem_nhds hh)).differentiableAt (by simp)
    change ‖fderiv ℝ (fun y => (fun z => bump z * f z) (y-c)) x‖ ≤ _
    rw [fderiv_comp_sub (f := fun z => bump z * f z),fderiv_fun_mul h₁ h₂]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,add_mul,mul_comm D]
    exact add_le_add (mul_le_mul hb (hf.slope _ hh) (norm_nonneg _) zero_le_one)
      (mul_le_mul hc (hD _) (norm_nonneg _) h₀)

theorem join_heights {a d : ℝ} (hD : ∀ x, ‖fderiv ℝ bump x‖ ≤ D)
    (he : 0 < ε) (hea : ε ≤ a/2) (hed : (1+D)*ε ≤ d)
    (A : Finset Lattice) (hc : ∀ i ∈ A, ∀ j ∈ A, color i = color j)
    (u : Lattice → X → ℝ) (hu : ∀ i ∈ A, Height ε (u i)) :
    ∃ v : X → ℝ, ContDiff ℝ 1 v ∧ (∀ x, v x ∈ Icc (-a/2) (a/2)) ∧
      (∀ x, ‖fderiv ℝ v x‖ ≤ d) ∧
      ∀ i ∈ A, ∀ x ∈ ball (center i) 2, v x = u i (x-center i) := by
  let v (x : X) := ∑ i ∈ A, localHeight (center i) (u i) x
  have hloc {i} (hi : i ∈ A) {x : X} (hx : x ∈ ball (center i) 3) :
      EqOn v (localHeight (center i) (u i)) (ball (center i) 3) := by
    intro y hy
    refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => (h hi).elim)
    exact (localized_zero (f := u j)
      (show y ∉ ball (center j) 3 from (disjoint_left.mp
        (disjoint_balls (hc i hi j hj) (Ne.symm hji)) hy))).self_of_nhds
  have hfree (x) (hx : ¬∃ i ∈ A, x ∈ ball (center i) 3) :
      v =ᶠ[𝓝 x] fun _ => 0 := by
    have hh : ∀ᶠ y in 𝓝 x, ∀ i ∈ A, localHeight (center i) (u i) y = 0 :=
      (eventually_all_finset A).mpr fun i hi => localized_zero fun h => hx ⟨i,hi,h⟩
    exact hh.mono fun _ hy => Finset.sum_eq_zero hy
  have hb (x) : |v x| ≤ ε ∧ ‖fderiv ℝ v x‖ ≤ d := by
    by_cases hw : ∃ i ∈ A, x ∈ ball (center i) 3
    · obtain ⟨i,hi,hx⟩ := hw
      obtain ⟨hv,hd⟩ := localized_bounds hD (hu i hi) hx
      rw [hloc hi hx hx,((hloc hi hx).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq]
      exact ⟨hv,hd.trans hed⟩
    · have h₀ := hfree x hw
      rw [h₀.self_of_nhds,h₀.fderiv_eq,fderiv_const_apply,norm_zero,abs_zero]
      have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
      exact ⟨he.le,(by positivity : 0 ≤ (1+D)*ε).trans hed⟩
  refine ⟨v,ContDiff.sum (fun i hi => localized_smooth (hu i hi) _),fun x => ?_,
    fun x => (hb x).2,?_⟩
  · rw [neg_div]
    exact abs_le.mp ((hb x).1.trans hea)
  · intro i hi x hx
    have hx' := ball_subset_ball (by norm_num : (2:ℝ) ≤ 3) hx
    have hχ : x-center i ∈ closedBall (0:X) bump.rIn :=
      mem_closedBall_zero_iff.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le)
    rw [hloc hi hx' hx',localHeight,bump.one_of_mem_closedBall hχ,one_mul]

end Curvature.Propagation
