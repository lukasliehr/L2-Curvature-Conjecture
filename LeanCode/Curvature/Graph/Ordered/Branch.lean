import Curvature.Graph.Ordered.Branch.Widths

/-!
# The branch at one weight and its ordering

Theorem 28.15(3), `st:a15-graph:ordered`. Keep the branch chosen by
the rectangle contraction. The initial lapse and the evaluation
functionals are those of the same inverse and the same Banach space.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.Rectangle.Data
open Ordered (aG aS aG_width)
variable {E Y M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ C cJ t : ℝ} {F : Domain E → Y} {J : E ≃L[ℝ] Y} {V : Y}
    (D : Data a ρ C F J)

theorem branch_inside (ht : |t| < width a ρ C) :
    pair t (D.branch t) ∈ openSet E a ρ := D.inside ht (D.spec ht).1

theorem branch_inside_aG (ht : |t| < aG a ρ C cJ) :
    pair t (D.branch t) ∈ openSet E a ρ := D.branch_inside (ht.trans_le (aG_width ..))

variable [CompleteSpace Y] (hf : ContDiffOn ℝ ∞ F (openSet E a ρ))
include hf

theorem branch_diff (ht : |t| < width a ρ C) : DifferentiableAt ℝ D.branch t :=
  ((D.smooth hf).contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp ht))).differentiableAt (by simp)

theorem deriv_initial (hV : Dx F 0 0 1 = V) : deriv D.branch 0 = - J.symm V := by
  rw [D.at_zero (D.branch_diff hf D.zero_mem),← hV]
  rfl

theorem deriv_bound (ht : |t| < width a ρ C) : ‖deriv D.branch t‖ ≤ 2*C^2 :=
  D.derivative_bound ht (D.branch_diff hf ht)

theorem deriv_formula (ht : |t| < width a ρ C) :
    deriv D.branch t = -((Dy F t (D.branch t)).inverse (Dx F t (D.branch t) 1)) :=
  D.derivative_formula ht (D.branch_diff hf ht)

theorem height_deriv (ht : |t| < width a ρ C) (L : E →L[ℝ] ℝ) :
    HasDerivAt (fun s => s + L (D.branch s)) (1 + L (deriv D.branch t)) t :=
  (hasDerivAt_id t).add (L.hasFDerivAt.comp_hasDerivAt t (D.branch_diff hf ht).hasDerivAt)

theorem evaluation_error (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ C) (ht : |t| < width a ρ C) :
    |L (deriv D.branch t) - L (deriv D.branch 0)| ≤ C^3 * (1+2*C^2)^2 * |t| := by
  rw [← map_sub,← Real.norm_eq_abs]
  refine (L.le_of_opNorm_le hL _).trans ((mul_le_mul_of_nonneg_left
    (D.derivative_change ht (D.branch_diff hf ht) (D.branch_diff hf D.zero_mem))
    D.positive.le).trans_eq ?_)
  ring

theorem ordered_of_initial (L : M → E →L[ℝ] ℝ) (hL : ∀ x, ‖L x‖ ≤ C)
    (hJ : ∀ x, cJ ≤ 1 + L x (deriv D.branch 0))
    (ht : |t| < aG a ρ C cJ) (x : M) :
    cJ / 2 ≤ 1 + L x (deriv D.branch t) := by
  have he := (D.evaluation_error hf (L x) (hL x) (ht.trans_le (aG_width ..))).trans
    (Ordered.order_error D.one ht)
  linarith [(abs_le.mp he).1,hJ x]

theorem ordered (_hc : 0 < cJ) (hV : Dx F 0 0 1 = V) (L : M → E →L[ℝ] ℝ)
    (hL : ∀ x, ‖L x‖ ≤ C) (hJ : ∀ x, cJ ≤ 1 + L x (-J.symm V))
    (ht : |t| < aG a ρ C cJ) (x : M) :
    cJ / 2 ≤ 1 + L x (deriv D.branch t) :=
  D.ordered_of_initial hf L hL (by rwa [D.deriv_initial hf hV]) ht x

theorem smooth_aG (cJ : ℝ) :
    ContDiffOn ℝ ∞ D.branch (Ioo (-(aG a ρ C cJ)) (aG a ρ C cJ)) :=
  (D.smooth hf).mono fun _ ht => abs_lt.mp ((abs_lt.mpr ht).trans_le (aG_width ..))

theorem branch_spec (hc : 0 < cJ) (hV : Dx F 0 0 1 = V) (L : M → E →L[ℝ] ℝ)
    (hL : ∀ x, ‖L x‖ ≤ C) (hJ : ∀ x, cJ ≤ 1 + L x (-J.symm V))
    (ht : |t| < aG a ρ C cJ) :
    ‖D.branch t‖ ≤ radius ρ C ∧ F (pair t (D.branch t)) = 0 ∧
    (∀ v, ‖v‖ ≤ radius ρ C → F (pair t v) = 0 → v = D.branch t) ∧
    (Dy F t (D.branch t)).IsInvertible ∧ ‖(Dy F t (D.branch t)).inverse‖ ≤ 2*C ∧
    ‖D.branch t‖ ≤ 2*C^2*|t| ∧ ‖deriv D.branch t‖ ≤ 2*C^2 ∧
    ∀ x, cJ / 2 ≤ 1 + L x (deriv D.branch t) := by
  have ht' := ht.trans_le (aG_width ..)
  exact ⟨(D.spec ht').1,D.root ht',fun _ => D.unique ht',(D.invertible ht').1,
    (D.invertible ht').2,D.small ht',D.deriv_bound hf ht',D.ordered hf hc hV L hL hJ ht⟩

end Curvature.Graph.Rectangle.Data
