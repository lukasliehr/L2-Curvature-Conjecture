import Curvature.Sharp.SingleBlock.Parts.Compact

/-!
# Grouping the spatial derivatives in the cutoff test

For Lemma 23.18 only the undifferentiated time integral, the
two bilinear gradient terms and a cutoff error need global bounds.
In particular the derivatives of the high-frequency vector enter
the main term as a single divergence.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock
open Sobolev (Gradient axis HasWeakDeriv classicalGradient)
open Heat.Plane.Exhaustion (χ radius)
variable {v H L : X → ℂ} {g V : X → Vec} {d : ℝ}
    (hw : ∀ i, HasWeakDeriv volume ⊤ [axis i] v (fun x => g x i))
    (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L)

namespace Parts

def dot (u w : Vec) : ℂ := ∑ i, u i * w i

theorem dot_bound (u w : Vec) : ‖dot u w‖ ≤ ‖u‖ * ‖w‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans_eq ?_
  rw [← Sobolev.gradient_norm_sq,← Sobolev.gradient_norm_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

def cross (v : X → ℂ) (g V : X → Vec) (L : X → ℂ) (x : X) :=
  dot (g x) (V x) * L x + v x * dot (V x) (classicalGradient L x)

def boundary (n : ℕ) (v L : X → ℂ) (V : X → Vec) (x : X) :=
  ∑ i : Fin 2, (fderiv ℝ (χ n) x (axis i) : ℂ) * v x * V x i * L x

theorem cross_bound (x : X) : ‖cross v g V L x‖ ≤
    ‖g x‖ * ‖V x‖ * ‖L x‖ + ‖v x‖ * ‖V x‖ * ‖classicalGradient L x‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_assoc ‖v x‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (dot_bound ..) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (dot_bound ..) (norm_nonneg _))

theorem boundary_bound {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (x : X)
    (hb : ∀ i, ‖fderiv ℝ (χ n) x (axis i)‖ ≤ M) :
    ‖boundary n v L V x‖ ≤ (2*M) * (‖v x‖ * ‖V x‖ * ‖L x‖) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 2, M * ‖v x‖ * ‖V x‖ * ‖L x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [norm_mul,Complex.norm_real]
      have hv := PiLp.norm_apply_le (V x) i
      have hh := hb i
      gcongr
    _ = _ := by simp; ring

include hV hL
theorem expansion (n : ℕ) (x : X)
    (hd : (∑ i : Fin 2, fderiv ℝ V x (axis i) i) = (d:ℂ) * H x) :
    sumTest v g hV hL n x =
      (χ n x : ℂ) * ((d:ℂ) * (v x * H x * L x) + cross v g V L x) +
        boundary n v L V x := by
  unfold sumTest cross boundary dot
  simp_rw [test_apply,derivative]
  simp only [Fin.sum_univ_two] at hd ⊢
  linear_combination ((χ n x : ℂ) * v x * L x) * hd

end Parts
end Curvature.Sharp.SingleBlock
