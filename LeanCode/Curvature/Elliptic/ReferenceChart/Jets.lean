import Curvature.Elliptic.ReferenceChart.Classes

/-!
# Two other norms on the unweighted spatial classes

For `st:fd038-2:products`, the first tuple takes the square sum
over multi-indices. In the second tuple each order includes all
ordered strings as a Hilbert array, and the norms of the orders are
added. The zero order is present in both.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Weighted (JetIndex StringIndex derivative unweightedNorm)
open Connection.Buffer (H)
open Extension.Classical (Word toIndex)

abbrev Square (m : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : JetIndex m => L2Field E)

abbrev Rows (m : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  PiLp 1 (fun j : Fin (m+1) => PiLp 2 (fun _ : StringIndex j.val => L2Field E))

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Field E}

def squareMap (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Space m E →ₗ[ℝ] Square m E where
  toFun u := WithLp.toLp 2 fun α => H.read α u
  map_add' u v := PiLp.ext fun α => map_add (H.read α) u v
  map_smul' c u := PiLp.ext fun α => map_smul (H.read α) c u

def rowsMap (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Space m E →ₗ[ℝ] Rows m E where
  toFun u := WithLp.toLp 1 fun j => WithLp.toLp 2 fun σ => H.read (toIndex ⟨j,σ⟩) u
  map_add' u v := PiLp.ext fun j => PiLp.ext fun σ => map_add (H.read (toIndex ⟨j,σ⟩)) u v
  map_smul' c u := PiLp.ext fun j => PiLp.ext fun σ => map_smul (H.read (toIndex ⟨j,σ⟩)) c u

def orderedSum (m : ℕ) (f : Field E) :=
  ∑ j : Fin (m+1), eLpNorm (D j.val f) 2 volume

theorem squareMap_norm {u : Space m E} (he : ⇑(H.value m u) =ᵐ[volume] f) :
    unweightedNorm ⊤ m f = ‖squareMap m E u‖ₑ := by
  apply ENNReal.rpow_left_injective (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,Weighted.unweightedNorm_sq,Weighted.unweightedSq,
    Weighted.vol_top,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_congr_ae (partial_ae he α),← Lp.enorm_def,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rfl

theorem order_norm {u : Space m E} (he : ⇑(H.value m u) =ᵐ[volume] f) (j : Fin (m+1)) :
    eLpNorm (D j.val f) 2 volume = ‖rowsMap m E u j‖ₑ := by
  have hh (σ : StringIndex j.val) :
      (fun x => D j.val f x σ) =ᵐ[volume] rowsMap m E u j σ :=
    partial_ae he (toIndex ⟨j,σ⟩)
  have hc (σ : StringIndex j.val) : MemLp (fun x => D j.val f x σ) 2 volume :=
    (Lp.memLp (rowsMap m E u j σ)).ae_eq (hh σ).symm
  have hm : MemLp (D j.val f) 2 volume := memLp_piLp_iff.mpr hc
  apply (ENNReal.toReal_eq_toReal_iff' hm.2.ne enorm_ne_top).mp
  rw [toReal_enorm]
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp
  rw [Sobolev.eLpNorm_two_sq hm,PiLp.norm_sq_eq_of_L2]
  have hi (σ : StringIndex j.val) (_ : σ ∈ Finset.univ) :
      Integrable (fun x => ‖D j.val f x σ‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (hc σ).1).mp (hc σ)
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Sobolev.eLpNorm_two_sq (hc σ),eLpNorm_congr_ae (hh σ),Lp.norm_def]

theorem rowsMap_norm {u : Space m E} (he : ⇑(H.value m u) =ᵐ[volume] f) :
    orderedSum m f = ‖rowsMap m E u‖ₑ := by
  rw [← ofReal_norm,PiLp.norm_eq_of_L1,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact Finset.sum_congr rfl fun j _ => (order_norm he j).trans (ofReal_norm _).symm

end Curvature.Elliptic.ReferenceChart
