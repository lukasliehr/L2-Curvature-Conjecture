import Curvature.Parabolic.GraphSetting.Coordinates
import Curvature.Analysis.MixedProduct.Open
import Curvature.Sobolev.Multinomial

/-!
# Compact perturbations of Cartesian graph data

Every multi-index is counted once, with the sum of the two
Frobenius lengths taken before the supremum. The pointwise
metric perturbation is measured in Euclidean operator norm.
-/

open Filter Set Matrix Metric
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat grad Γ)
open Sobolev (Domain axis MultiIndex indices)

structure Data (R : ℝ) (g k : Field) : Prop where
  pos : 0 < R
  metric : ContDiff ℝ ∞ g
  tensor : ContDiff ℝ ∞ k
  positive : ∀ x, (g x).PosDef
  symm : ∀ x, (k x).IsSymm
  exterior : ∀ x : Ambient, R < ‖x‖ → g x = 1 ∧ k x = 0

def entry (g k : Field) (m : MultiIndex 3) (x : Ambient) : ℝ :=
  ‖Mixed.derivs axis m (fun y => g y - 1) x‖ + ‖Mixed.derivs axis m k x‖

def size (n : ℕ) (g k : Field) : ℝ :=
  ∑ m ∈ indices 3 n, ⨆ x, entry g k m x

def deviation (g : Field) : ℝ := ⨆ x, ‖euclideanOperator (g x - 1)‖

theorem entry_nonneg (g k : Field) (m : MultiIndex 3) (x : Ambient) :
    0 ≤ entry g k m x := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem size_nonneg (n : ℕ) (g k : Field) : 0 ≤ size n g k :=
  Finset.sum_nonneg fun m _ => Real.iSup_nonneg (entry_nonneg g k m)

theorem deviation_nonneg (g : Field) : 0 ≤ deviation g :=
  Real.iSup_nonneg fun _ => norm_nonneg _

private theorem compact_derivs {R : ℝ} {a : Field} (ha : ∀ x : Ambient, R < ‖x‖ → a x = 0)
    (m : MultiIndex 3) : HasCompactSupport (Mixed.derivs axis m a) := by
  have hc : HasCompactSupport a := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Ambient) R) ?_
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (ha x h))
  suffices hh : tsupport (Mixed.derivs axis m a) ⊆ tsupport a from
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hh
  unfold Mixed.derivs
  induction (Mixed.word m).map axis with
  | nil => exact Subset.rfl
  | cons v l ih => exact (tsupport_fderiv_apply_subset ℝ v).trans ih

namespace Data
variable {R : ℝ} {g k : Field} (h : Data R g k)

include h

theorem metric_symm (x : Ambient) : (g x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (h.positive x).isHermitian

theorem grad_symm (x : Ambient) (i : Fin 3) : (grad g x i).IsSymm :=
  RicciCoordinates.part_symm isOpen_univ
    (h.metric.differentiable (by simp) x) (fun y _ => h.metric_symm y) (mem_univ _) i

theorem christoffel (x : Ambient) (a b d : Fin 3) :
    Γ g a b d x = (1/2:ℝ) * ∑ m, (g x)⁻¹ a m *
      (grad g x b m d + grad g x d m b - grad g x m b d) := by
  unfold Γ RicciCoordinates.G RicciCoordinates.L
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(h.grad_symm x b).apply m d,(h.grad_symm x d).apply m b]

theorem entry_bounded (m : MultiIndex 3) : BddAbove (range (entry g k m)) := by
  have hh {a : Field} (ha : ContDiff ℝ ∞ a) (hc : ∀ x : Ambient, R < ‖x‖ → a x = 0) :
      ∃ B, ∀ x, ‖Mixed.derivs axis m a x‖ ≤ B :=
    (compact_derivs hc m).exists_bound_of_continuous
      (contDiffOn_univ.mp (Mixed.smooth_derivs axis ha.contDiffOn isOpen_univ m)).continuous
  obtain ⟨A,hA⟩ := hh (h.metric.sub contDiff_const) (fun x hx => sub_eq_zero.mpr (h.exterior x hx).1)
  obtain ⟨B,hB⟩ := hh h.tensor (fun x hx => (h.exterior x hx).2)
  exact ⟨A+B,forall_mem_range.mpr fun x => add_le_add (hA x) (hB x)⟩

theorem entry_le {n : ℕ} {m : MultiIndex 3} (hm : m ∈ indices 3 n) (x : Ambient) :
    entry g k m x ≤ size n g k :=
  (le_ciSup (h.entry_bounded m) x).trans
    (Finset.single_le_sum (f := fun m => ⨆ y, entry g k m y)
      (fun i _ => Real.iSup_nonneg (entry_nonneg g k i)) hm)

theorem op_le (x : Ambient) : ‖euclideanOperator (g x - 1)‖ ≤ size 0 g k := by
  refine (opNorm_le_frobenius _).trans ((le_add_of_nonneg_right (norm_nonneg (k x))).trans ?_)
  simpa only [entry,Mixed.derivs_zero] using h.entry_le
    (n := 0) (m := 0) (by simp) x

theorem deviation_bounded :
    BddAbove (range (fun x => ‖euclideanOperator (g x - 1)‖)) :=
  ⟨size 0 g k,forall_mem_range.mpr h.op_le⟩

theorem deviation_le (x : Ambient) : ‖euclideanOperator (g x - 1)‖ ≤ deviation g :=
  le_ciSup h.deviation_bounded x

end Data
end Curvature.Parabolic.Graph
