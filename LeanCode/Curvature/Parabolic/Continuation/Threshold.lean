import Curvature.Parabolic.Continuation.Parameters
import Curvature.Parabolic.Graph.CoefficientMap.Cost

/-!
# Numerical constants for continuation

Definition 21.10 (`st:paracont-b:threshold`). The leading forcing
constant uses the derivative maxima at the single compact set
with slope radius one and all ambient derivatives zero. None of
these constants use the size of an actual data set.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Threshold
open Graph (Plane gamma)
open Graph.Coefficient (E E_nonneg)
open Coefficients (δ₀ δ₀_pos)

def K (m : ℕ) := Real.sqrt 2 * (2*(m:ℝ)-1)
def C (m : ℕ) := K m ^ ((m:ℝ)^2/8)
def Gstar := 1 + ∑ m ∈ Finset.Icc 1 6, C m
def Hstar := 3 + ∑ j ∈ Finset.Icc 1 5, E j 1 0
def Nstar : ℕ := 5 * 10^5
def Lstar := (Nstar:ℝ) * Hstar * Gstar^6
def Cstar := (3:ℝ) ^ ((5:ℝ)/2) * Real.sqrt 21 * Lstar
def ε := min (min ε₀ (1/10)) (min (δ₀/8) (1/(4*Cstar)))

theorem K_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ K m := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num)) (by linarith)

theorem C_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ C m :=
  Real.one_le_rpow (K_one hm) (by positivity)

theorem Gstar_one : 1 ≤ Gstar :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ h =>
    zero_le_one.trans (C_one (Finset.mem_Icc.mp h).1))

theorem C_le {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 6) : C m ≤ Gstar :=
  (Finset.single_le_sum (f := C) (fun _ h => zero_le_one.trans (C_one (Finset.mem_Icc.mp h).1))
    (Finset.mem_Icc.mpr ⟨hm,hm'⟩)).trans (le_add_of_nonneg_left zero_le_one)

theorem Hstar_three : 3 ≤ Hstar :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => E_nonneg j zero_le_one le_rfl)

theorem E_le {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) : E j 1 0 ≤ Hstar :=
  (Finset.single_le_sum (f := fun i => E i 1 0) (fun i _ => E_nonneg i zero_le_one le_rfl)
    (Finset.mem_Icc.mpr ⟨hj,hj'⟩)).trans (le_add_of_nonneg_left (by norm_num))

theorem Nstar_eq : Nstar = 500000 := by decide

theorem Lstar_one : 1 ≤ Lstar :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num [Nstar]) ((by norm_num : (1:ℝ) ≤ 3).trans Hstar_three))
      (one_le_pow₀ Gstar_one)

theorem Cstar_pos : 0 < Cstar :=
  mul_pos (mul_pos (by positivity) (by positivity)) (zero_lt_one.trans_le Lstar_one)

theorem positive : 0 < ε :=
  lt_min (lt_min ε₀_pos (by norm_num)) (lt_min (div_pos δ₀_pos (by norm_num))
    (one_div_pos.mpr (mul_pos (by norm_num) Cstar_pos)))

theorem small : ε ≤ min ε₀ (1/10) := min_le_left _ _
theorem delta : ε ≤ δ₀/8 := (min_le_right _ _).trans (min_le_left _ _)
theorem absorb : Cstar*ε ≤ 1/4 := by
  have h : ε ≤ 1/(4*Cstar) := (min_le_right _ _).trans (min_le_right _ _)
  have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) Cstar_pos)).mp h
  linarith

theorem leading : (3:ℝ)^((5:ℝ)/2) * Lstar * ε ≤ 1/4 := by
  have h : (3:ℝ)^((5:ℝ)/2) ≤ (3:ℝ)^((5:ℝ)/2) * Real.sqrt 21 :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by norm_num))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (zero_le_one.trans Lstar_one)) positive.le).trans absorb

theorem inverse {g : RicciCoordinates.Mat 3} {p : Plane}
    (hs : g.IsSymm) (hg : ‖euclideanOperator (g-1)‖ ≤ ε) (hp : ‖p‖ ≤ ε) :
    ‖(gamma g p)⁻¹-1‖ ≤ δ₀/2 := by
  have he := small.trans (min_le_right _ _)
  exact (Graph.inverse_bounds hs hg (by linarith)
    (hp.trans (by linarith [positive]))).2.2.2.trans (by linarith [delta,δ₀_pos])

end Curvature.Parabolic.Continuation.Threshold
