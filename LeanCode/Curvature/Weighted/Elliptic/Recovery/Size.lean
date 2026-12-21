import Curvature.Weighted.Elliptic.Buffer

/-!
# Ordered norms on measurable subsets of a chart

For `sc:weighted-elliptic:local-recovery`, form weak derivatives
on the ambient open set and restrict only the integration measure.
In particular the two mixed orders both occur in the Hessian.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set X} {U : Region}

def size (U : Region) (m : ℕ) (K : Set X) (u : X → E) :=
  (∑ a : Fin (m+1), eLpNorm (ordered U a.val u) 2 (volume.restrict K)^2) ^ (1/2:ℝ)

theorem size_sq (U : Region) (m : ℕ) (K : Set X) (u : X → E) :
    size U m K u ^ 2 = ∑ a : Fin (m+1), eLpNorm (ordered U a.val u) 2 (volume.restrict K)^2 := by
  rw [size,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem size_empty (U : Region) (m : ℕ) (u : X → E) : size U m ∅ u = 0 := by
  simp [size,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]

theorem size_mono (U : Region) (m : ℕ) (h : K ⊆ L) (u : X → E) :
    size U m K u ≤ size U m L u := by
  apply le_of_sq_eNorm
  rw [size_sq,size_sq]
  exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ zero_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)) 2

theorem size_finite [CompleteSpace E] {u : X → E} {m : ℕ}
    (hu : LocalSobolev U m u) (hs : K ⊆ U) (hc : IsCompact K) : size U m K u < ⊤ := by
  rw [size]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.mpr fun a _ =>
    ENNReal.pow_ne_top (hu.ordered_local (Nat.le_of_lt_succ a.isLt) _ hs hc).2.ne)

theorem one_sq (U : Region) (K : Set X) (u : X → E) :
    size U 1 K u ^ 2 = eLpNorm u 2 (volume.restrict K)^2 +
      eLpNorm (gradient U u) 2 (volume.restrict K)^2 := by
  have he (x : X) : ‖ordered U 0 u x‖ = ‖u x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  have h₀ : eLpNorm (ordered U 0 u) 2 (volume.restrict K) =
      eLpNorm u 2 (volume.restrict K) := eLpNorm_congr_norm_ae (.of_forall he)
  have h₁ : eLpNorm (ordered U 1 u) 2 (volume.restrict K) =
      eLpNorm (gradient U u) 2 (volume.restrict K) :=
    eLpNorm_congr_norm_ae (.of_forall fun x => (gradient_eq_ordered U u x).symm)
  rw [size_sq,Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) h₀) (congrArg (· ^ 2) h₁)

theorem two_sq (U : Region) (K : Set X) (u : X → E) :
    size U 2 K u ^ 2 = size U 1 K u ^ 2 + eLpNorm (hessian U u) 2 (volume.restrict K)^2 := by
  have h₂ : eLpNorm (ordered U 2 u) 2 (volume.restrict K) =
      eLpNorm (hessian U u) 2 (volume.restrict K) :=
    eLpNorm_congr_norm_ae (.of_forall fun x => (hessian_eq_ordered U u x).symm)
  rw [size_sq,size_sq,Fin.sum_univ_three,Fin.sum_univ_two]
  exact congrArg₂ (· + ·) rfl (congrArg (· ^ 2) h₂)

theorem value_le (U : Region) (K : Set X) (u : X → E) :
    eLpNorm u 2 (volume.restrict K) ≤ size U 1 K u :=
  le_of_sq_eNorm (by rw [one_sq]; exact le_self_add)

theorem gradient_le (U : Region) (K : Set X) (u : X → E) :
    eLpNorm (gradient U u) 2 (volume.restrict K) ≤ size U 1 K u :=
  le_of_sq_eNorm (by rw [one_sq]; exact le_add_self)

theorem size_le (U : Region) (K : Set X) (u : X → E) :
    size U 2 K u ≤ size U 1 K u + eLpNorm (hessian U u) 2 (volume.restrict K) := by
  apply le_of_sq_eNorm
  rw [two_sq]
  simpa only [ENNReal.rpow_two] using ENNReal.add_rpow_le_rpow_add
    (size U 1 K u) (eLpNorm (hessian U u) 2 (volume.restrict K)) (by norm_num : (1:ℝ) ≤ 2)

end Recovery
end Curvature.Weighted.Elliptic
