import Curvature.Einstein.ConstraintFields
import Curvature.Einstein.Reduced
import Curvature.Einstein.FilledRegions
import Curvature.Einstein.Reduction.Rows

/-!
# Canonical smooth Cauchy data and their L⁶ increment

For `st:fm029-7:canonical-slab`, the time row of the initial metric
agrees exactly with that of η. Thus the full entry norm of the
increment equals the Frobenius norm of the spatial increment,
including both copies of each off-diagonal entry.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.CanonicalSlab

open Sobolev (axis Domain)
open CanonicalData (g₀ g₁)

variable {h k : ConstraintFields.Field} {Λ : ℝ}

theorem canonicalPatch (p : ConstraintFields.Patch univ h k) : CanonicalData.Patch univ h k :=
  ⟨isOpen_univ,fun i j => (p.metric i j).of_le (by simp),
    fun i j => (p.second i j).continuousOn,p.positive,p.symmetric⟩

section Smooth
open scoped Matrix.Norms.L2Operator

theorem data_smooth (p : ConstraintFields.Patch univ h k) :
    ContDiff ℝ ∞ (g₀ h) ∧ ContDiff ℝ ∞ (g₁ h k) := by
  have P := canonicalPatch p
  have hi (i j) : ContDiffOn ℝ ∞ (fun x => (h x)⁻¹ i j) univ :=
    RicciCoordinates.coord_regular p.inverse_smooth i j
  have he (i j l) : ContDiffOn ℝ ∞ (fun x => CanonicalData.dh h x i j l) univ :=
    ((p.metric j l).fderiv_of_isOpen isOpen_univ
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
  have ht : ContDiffOn ℝ ∞ (CanonicalData.trace h k) univ :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hi i j).mul (p.second i j)
  have hs (i) : ContDiffOn ℝ ∞ (fun x => CanonicalData.shift h x i) univ :=
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      (hi j l).mul ((he j l i).sub (contDiffOn_const.mul (he i j l)))
  constructor
  · apply contDiffOn_univ.mp
    apply symmetric_smooth
    intro i j
    simp_rw [fun x => P.g₀_val (mem_univ x)]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact p.metric _ _
  · apply contDiffOn_univ.mp
    apply symmetric_smooth
    intro i j
    simp_rw [fun x => P.g₁_val (mem_univ x)]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact contDiffOn_const.mul ht
    · exact hs _
    · exact hs _
    · exact (contDiffOn_const (c := (-2:ℝ))).mul (p.second _ _)

theorem data_values (p : ConstraintFields.Patch univ h k)
    (hb : ∀ x, ∀ v : SpatialVector,
      Λ⁻¹ * ‖v‖^2 ≤ dotProduct v.ofLp ((h x).mulVec v.ofLp) ∧
      dotProduct v.ofLp ((h x).mulVec v.ofLp) ≤ Λ * ‖v‖^2) :
    ∀ x, g₀ h x ∈ Filled.C Λ :=
  fun x => Filled.g₀_mem_C (canonicalPatch p) (mem_univ x) (hb x)

theorem entry_norm_sq (p : ConstraintFields.Patch univ h k) (x : Domain 3) :
    ‖entryEquiv 4 (g₀ h x) - entryEquiv 4 eta‖ ^ 2 =
      ∑ i, ∑ j, ((h x - 1) i j)^2 := by
  rw [← map_sub]
  change entryNorm (g₀ h x - eta) ^ 2 = _
  rw [entryNorm_sq]
  have hη : eta.val = block (-1) 0 0 1 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [eta,symmetric,Matrix.diagonal_apply,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
  have hv : (g₀ h x - eta).val = (g₀ h x).val - eta.val := rfl
  rw [hv,hη,(canonicalPatch p).g₀_val (mem_univ x),Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 3),Matrix.sub_apply,block_zero,block_succ,prepend_zero,
    prepend_succ,Pi.zero_apply,sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_add]

theorem data_continuous (p : ConstraintFields.Patch univ h k) :
    Continuous (fun x => entryEquiv 4 (g₀ h x)) :=
  (entryEquiv 4).continuous.comp (data_smooth p).1.continuous

end Smooth

open scoped Matrix.Norms.Frobenius

theorem entry_norm (p : ConstraintFields.Patch univ h k) (x : Domain 3) :
    ‖entryEquiv 4 (g₀ h x) - entryEquiv 4 eta‖ = ‖h x - 1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [entry_norm_sq p,frobenius_norm_sq]

theorem data_six (p : ConstraintFields.Patch univ h k)
    (hs : MemLp (h - fun _ => 1) 6 volume) :
    MemLp ((fun x => entryEquiv 4 (g₀ h x)) - fun _ => entryEquiv 4 eta) 6 volume :=
  hs.mono ((data_continuous p).sub continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x => (entry_norm p x).le)

end Curvature.Einstein.CanonicalSlab
