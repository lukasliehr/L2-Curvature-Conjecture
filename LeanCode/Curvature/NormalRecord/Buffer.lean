import Curvature.Extension.DatumNorms.Sizes
import Curvature.Strategy.Framed.PrefixRecord
import Curvature.Strategy.Selected.Cap

/-!
# The original buffer norm

For `st:fd180-1:normal-record`. The weight of the joined pair in the selected datum is the buffer
size `d_b` of `st:q2-unit:datum-norms` of its Cartesian matrix fields: the symmetric arrays embed
isometrically into the matrices with the Frobenius norm, and the derivatives commute with this map.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalRecord

open Atoms (weightedSum)
open Extension (DatumNorms.bufferSize DatumNorms.datumSize DatumNorms.euclidean)
open Extension.Classical (ReferenceData classicalPartial eSym matrixField symEntries)
open Strategy.NormalGraph (referenceSize)
open Weighted (X)

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

private theorem iterated {v : X → E} (l : List X) (hv : ContDiff ℝ (1 + l.length : ℕ) v) (x : X) :
    Sobolev.directional l v x = iteratedFDeriv ℝ l.length v x l.get := by
  have he := Sobolev.directional_eq_iteratedFDeriv isOpen_univ
    (hv.of_le (Nat.cast_le.mpr (Nat.le_add_left _ _))).contDiffOn le_rfl l.get (mem_univ x)
  rwa [List.ofFn_get] at he

/-- A linear isometry of the values commutes with the derivatives. -/
theorem partial_isometry (L : E →ₗᵢ[ℝ] F) {u : X → E} (hu : ContDiff ℝ ∞ u) (α : Weighted.Index) :
    classicalPartial α (fun x => L (u x)) = fun x => L (classicalPartial α u x) := by
  let l := Sobolev.coordinateDirections α
  have hs : ContDiff ℝ (1 + l.length : ℕ) u :=
    hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have ht : ContDiff ℝ (1 + l.length : ℕ) fun x => L (u x) :=
    L.toContinuousLinearMap.contDiff.comp hs
  funext x
  change Sobolev.directional l _ x = L (Sobolev.directional l u x)
  rw [iterated l ht,iterated l hs]
  exact congrArg (fun M => M l.get) (L.toContinuousLinearMap.iteratedFDeriv_comp_left
    hs.contDiffAt (Nat.cast_le.mpr (Nat.le_add_left _ _)))

/-- The weighted sums are invariant under a linear isometry of the values. -/
theorem weightedSum_isometry (L : E →ₗᵢ[ℝ] F) {u : X → E} (hu : ContDiff ℝ ∞ u) (j : ℕ) (δ : ℝ) :
    weightedSum j δ (fun x => L (u x)) = weightedSum j δ u := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [partial_isometry L hu]
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [← map_smul,L.norm_map]

end Isometry

/-- The buffer sum of a smooth matrix field. -/
theorem bufferSize_eq {F : X → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContDiff ℝ ∞ F) (r : ℕ) (δ : ℝ) :
    DatumNorms.bufferSize F r δ = weightedSum r δ F := by
  rw [Atoms.weightedSum_eq hF]
  exact Finset.sum_congr rfl fun α _ => Extension.DatumNorms.part_base hF δ α.val

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The size of the joined pair in the selected datum is the buffer size
`d_b = H_b(g-e;2,-1/2) + H_b(k;1,-3/2)` of its Cartesian matrix fields. -/
theorem referenceSize_buffer (Z : ReferenceData A) : referenceSize Z =
    DatumNorms.datumSize DatumNorms.bufferSize (matrixField Z.g) (matrixField Z.k) 0 := by
  have hg : ContDiff ℝ ∞ fun x => Z.g x - eSym := Z.fields.g_smooth.sub contDiff_const
  have hk : ContDiff ℝ ∞ Z.k := Z.fields.k_smooth
  have he : (fun x => matrixField Z.g x - DatumNorms.euclidean) =
      fun x => symEntries (Z.g x - eSym) := by
    funext x
    rw [map_sub]
    exact congrArg (matrixField Z.g x - ·) Extension.Classical.entries_e.symm
  have h₁ : ContDiff ℝ ∞ fun x => symEntries (Z.g x - eSym) :=
    symEntries.toContinuousLinearMap.contDiff.comp hg
  have h₂ : ContDiff ℝ ∞ (matrixField Z.k) := symEntries.toContinuousLinearMap.contDiff.comp hk
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (weightedSum_isometry symEntries hg 2 (-1/2)).symm.trans ?_
    refine (bufferSize_eq h₁ 2 (-1/2)).symm.trans ?_
    exact congrArg (fun F => DatumNorms.bufferSize F 2 (-1/2)) he.symm
  · exact (weightedSum_isometry symEntries hk 1 (-3/2)).symm.trans (bufferSize_eq h₂ 1 (-3/2)).symm

end Curvature.NormalRecord
