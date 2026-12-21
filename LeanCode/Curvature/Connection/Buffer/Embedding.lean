import Curvature.Connection.Buffer.Bounded
import Curvature.Connection.Buffer.Sobolev

/-!
# The two-derivative gain in dimension three

Lemma 39.7 (`st:fm042-1:coordinate-calculus`). Each spatial jet is
evaluated by the Fourier representative of the corresponding derivative.
This gives a linear map with the exact sum norm on both spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer.H

open Weighted (X JetIndex)
open Sobolev (L2Class Hs axis embeddingConstant)

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

private theorem threshold (r : ℕ) :
    (r:ℝ) + (↑(3:ℕ) : ℝ) / 2 < (↑(r+2:ℕ) : ℝ) := by push_cast; norm_num

def spatial (α : JetIndex r) : H (r+2) E →L[ℝ] (X →ᵇ E) :=
  (Hs.representativeMap
    (Hs.derivative_threshold (threshold r) (Sobolev.mem_indices.mp α.property))).comp
      ((Hs.derivativeOp (↑(r+2:ℕ) : ℝ) α.val).comp (fourier (r+2)))

theorem spatial_eq (u : H (r+2) E) (α : JetIndex r) :
    ⇑(spatial α u) =
      Mixed.derivs axis α.val (Hs.realRepresentative (fourier (r+2) u)) := by
  rw [Mixed.derivs_axis,Hs.real_partial_representative (threshold r) _
    (Sobolev.mem_indices.mp α.property)]
  rfl

def embedding (r : ℕ) : H (r+2) E →L[ℝ] Cb r E :=
  (join spatial).codRestrict _ fun u =>
    Cb.mem (Hs.realRepresentative_contDiff (threshold r) (fourier _ u)) (spatial_eq u)

theorem embedding_eq (u : H (r+2) E) :
    Cb.field (embedding r u) = Hs.realRepresentative (fourier (r+2) u) := by
  exact (spatial_eq u (zero r)).trans (Mixed.derivs_zero axis _)

theorem embedding_ae (u : H (r+2) E) :
    Cb.field (embedding r u) =ᵐ[volume] value (r+2) u := by
  rw [embedding_eq,← physical]
  exact Hs.realRepresentative_ae
    ((le_add_of_nonneg_left (Nat.cast_nonneg r)).trans_lt (threshold r)) _ _

theorem embedding_bound (u : H (r+2) E) :
    ‖embedding r u‖ ≤ (Fintype.card (JetIndex r) : ℝ) *
      (embeddingConstant 3 2).toReal * 2^(r+2) * ‖u‖ := by
  let c := (embeddingConstant 3 2).toReal
  have he : (↑(r+2:ℕ) : ℝ) - (r:ℝ) = 2 := by push_cast; ring
  have h (α : JetIndex r) : ‖Cb.read α (embedding r u)‖ ≤ c * ‖fourier (r+2) u‖ := by
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
    rw [Cb.represents,embedding_eq,Mixed.derivs_axis]
    have hb := Hs.real_partial_bound (threshold r) (fourier _ u)
      (Sobolev.mem_indices.mp α.property) x
    exact (hb.1.trans hb.2).trans_eq (by rw [he])
  rw [Cb.norm_eq]
  refine (Finset.sum_le_sum (fun α _ => h α)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc, mul_assoc _ (_ ^ _) ‖u‖]
  exact mul_le_mul_of_nonneg_left (bounds u).2 (by unfold c; positivity)

end Curvature.Connection.Buffer.H
