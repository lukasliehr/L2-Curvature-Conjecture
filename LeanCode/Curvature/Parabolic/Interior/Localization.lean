import Curvature.Parabolic.Interior.Energy

/-!
# Multiplication by the fourth power of the cutoff

Two applications of the squared-length inequality give the
one-sided bound for the cutoff. The cross term is estimated by
Cauchy–Schwarz and the retained negative square of the second
spatial derivative of the array.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior

open Graph (Plane)
open Sobolev (axis)

variable {A : Event → RicciCoordinates.Mat 2} {V : Event → Plane}
    {x : Event} {B K H : ℝ} {ψ u v : Event → ℝ} {U : Set Event}

private theorem sum_bound {C : ℝ} {f : Fin 2 → ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ 2*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem pair_bound {C : ℝ} (ha : Elliptic (A x)) {f : Fin 2 → Fin 2 → ℝ}
    (h : ∀ i j, |f i j| ≤ C) :
    |∑ i, ∑ j, A x i j * f i j| ≤ 8*C := by
  refine (sum_bound (C := 2*(2*C)) fun i => sum_bound fun j => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (ha.entry i j) (h i j) (abs_nonneg _) zero_le_two

theorem cutoff_L (ha : Elliptic (A x)) (_hK : 1 ≤ K) (hB : 0 ≤ B)
    (hv : ‖V x‖ ≤ K * (1 + H)) (hH : 0 ≤ H)
    (ht : |dt ψ x| ≤ B) (hd : ∀ i, |D ψ x i| ≤ B)
    (hh : ∀ i j, |D (D ψ) x i j| ≤ B) :
    L A V ψ x ≤ driftCost K B * (1 + H) := by
  have ha' := pair_bound ha hh
  have hv' : |∑ i, V x i * D ψ x i| ≤ 2*(K * (1+H) * B) := by
    refine sum_bound fun i => ?_
    rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le (V x) i).trans hv) (hd i) (abs_nonneg _)
      ((norm_nonneg _).trans hv)
  simp only [L,smul_eq_mul,driftCost]
  linarith only [(abs_le.mp ht).2,(abs_le.mp ha').1,(abs_le.mp hv').1,mul_nonneg hB hH]

def fourth (ψ : Event → ℝ) (x : Event) := ψ x ^ 4

theorem fourth_smooth (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (fourth ψ) := hψ.pow 4

theorem D_fourth (hψ : ContDiff ℝ ∞ ψ) (x : Event) (i : Fin 2) :
    D (fourth ψ) x i = 4 * ψ x^3 * D ψ x i := by
  have hh := ((slice_diff (hψ.differentiable (by simp) x)).hasFDerivAt.pow 4).fderiv
  rw [D_apply,D_apply]
  unfold fourth
  rw [hh]
  norm_num

private theorem L_power_two (ha : Elliptic (A x)) (V : Event → Plane)
    (hu : ContDiff ℝ ∞ u) :
    L A V (fun y => u y^2) x ≤ 2 * u x * L A V u x := by
  have he : sqLen u = (fun y => u y ^ 2) := by ext; simp [sqLen]
  rw [← he]
  exact (L_sq isOpen_univ hu.contDiffOn (mem_univ _) ha V).trans
    ((sub_le_self _ (sq_nonneg _)).trans_eq (by rw [Real.inner_apply]; ring))

theorem L_fourth (ha : Elliptic (A x)) (V : Event → Plane)
    (hψ : ContDiff ℝ ∞ ψ) :
    L A V (fourth ψ) x ≤ 4 * ψ x^3 * L A V ψ x := by
  have h : fourth ψ = (fun y => (ψ y^2)^2) := funext fun _ => by unfold fourth; ring
  rw [h]
  refine (L_power_two ha V (hψ.pow 2)).trans ?_
  exact (mul_le_mul_of_nonneg_left (L_power_two ha V hψ) (by positivity : 0 ≤ 2 * ψ x^2)).trans_eq
    (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Event → E}

theorem cutoff_cross (ha : Elliptic (A x)) (hψ : ContDiff ℝ ∞ ψ) (hp : 0 ≤ ψ x)
    (hd : ∀ i, |D ψ x i| ≤ B) (hP : DifferentiableAt ℝ (D P) x) :
    |∑ i, ∑ j, A x i j * (D (fourth ψ) x i * D (sqLen (D P)) x j +
      D (fourth ψ) x j * D (sqLen (D P)) x i)| ≤
        128*B*ψ x^3*‖D P x‖*‖D (D P) x‖ := by
  let C := (4*ψ x^3*B) * (2*‖D P x‖*‖D (D P) x‖)
  have he (i j) : |D (fourth ψ) x i * D (sqLen (D P)) x j| ≤ C := by
    rw [abs_mul,D_fourth hψ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4 * ψ x^3)]
    have hb := (abs_nonneg _).trans (hd i)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd i) (by positivity)) (D_sq_le hP j)
      (abs_nonneg _) (by positivity)
  refine (pair_bound (C := C+C) ha fun i j =>
    (abs_add_le ..).trans (add_le_add (he i j) (he j i))).trans_eq ?_
  unfold C
  ring

end Curvature.Parabolic.Interior
