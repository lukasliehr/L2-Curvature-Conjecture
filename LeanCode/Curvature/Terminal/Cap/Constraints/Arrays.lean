import Curvature.Extension.Classical.Data
import Curvature.Extension.Classical.Maps
import Curvature.Harmonic.InteriorHessian.Matrix

/-!
# Symmetric representatives and their Cartesian norms

Lemma 125.6 (`st:fd188-1:cap-data`). The nine entries of the
extension datum use the Euclidean subspace norm. Its inclusion into
all matrices is an isometry for the Frobenius norm. Apply that
inclusion to each weak partial, including the zeroth order term.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Extension.Classical (X Sym Matrix3 entries mem_Sym matrixField matrix_length_sq
  Data eSym entries_e finite_ball_data map_weak)
open Weighted (LocalSobolev JetIndex derivative derivative_unique unweightedNorm unweightedSq)

variable {A : X → Matrix3} {U : Set X}

/-- No continuation choices are needed for total symmetric representatives. -/
def symmetricField (A : X → Matrix3) (ha : ∀ x, (A x).IsSymm) : X → Sym :=
  fun x => ⟨entries.symm (A x),(mem_Sym _).mpr (ha x)⟩

theorem symmetricField_eq (ha : ∀ x, (A x).IsSymm) :
    matrixField (symmetricField A ha) = A := rfl

theorem symmetricField_smooth (ha : ∀ x, (A x).IsSymm) (hs : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (symmetricField A ha) U := by
  refine (Sym.orthogonalProjectionOnto.contDiff.comp_contDiffOn
    (entries.symm.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hs)).congr ?_
  exact fun x _ => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (symmetricField A ha x)).symm

local instance : InnerProductSpace ℝ Matrix3 := Harmonic.InteriorHessian.frobeniusInner 3

theorem unweighted_matrix {Ω : Weighted.Region} {s : ℕ} {u : X → Sym}
    (hu : LocalSobolev Ω s u) :
    unweightedNorm Ω s u = unweightedNorm Ω s (matrixField u) := by
  let T : Sym →L[ℝ] Matrix3 := entries.toLinearMap.toContinuousLinearMap.comp Sym.subtypeL
  have ht (z : Sym) : ‖z‖ = ‖T z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (matrix_length_sq z.val).trans (frobenius_norm_sq (T z)).symm
  unfold unweightedNorm unweightedSq
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  apply congrArg (· ^ 2)
  apply eLpNorm_congr_norm_ae
  filter_upwards [derivative_unique (map_weak T hu α)] with x hx
  exact (ht (derivative Ω α.val u x)).trans (congrArg norm hx).symm

theorem delta_matrix (d : Data) :
    d.δ = unweightedNorm (Weighted.ball 1) 2 (fun x => matrixField d.g x - 1) +
      unweightedNorm (Weighted.ball 1) 1 (matrixField d.k) := by
  have he : matrixField d.perturbation = fun x => matrixField d.g x - 1 := by
    funext x
    change entries ((d.g x).val - eSym.val) = entries (d.g x).val - 1
    rw [map_sub]
    exact congrArg (entries (d.g x).val - ·) entries_e
  exact congrArg₂ (· + ·)
    ((unweighted_matrix (finite_ball_data d.contains d.perturbation_smooth 2).1).trans
      (congrArg (unweightedNorm (Weighted.ball 1) 2) he))
    (unweighted_matrix (finite_ball_data d.contains d.k_smooth 1).1)

end Curvature.Terminal.Cap
