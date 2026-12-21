import Curvature.WaveAtlas.Spatial.Indices
import Curvature.WaveAtlas.Spatial.Translation
import Curvature.Sobolev.ComplexTests

/-!
# Comparing all orders of the gradient to the positive orders of a field

Lemma 132.18 (`st:fd203-3:spatial`). Evaluate one coordinate of the
weak partial of the gradient, commute the constant directions on tests,
and sum squared norms before applying the multiplicity bounds.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas.Spatial

open Weighted
open Sobolev (classicalGradient Gradient directional coordinateDirections axis)
open Mixed (unitIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Region} {p : X} {f g : X → E}

theorem smooth_gradient (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (classicalGradient f) U :=
  (contDiffOn_piLp 2).mpr fun _ =>
    (hf.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

variable [FiniteDimensional ℝ E]

theorem gradient_partial (hf : ContDiffOn ℝ ∞ f U) (α : Index) (i : Fin 3) :
    derivative U (α + unitIndex i) f =ᵐ[vol U]
      fun x => derivative U α (classicalGradient f) x i := by
  letI := FiniteDimensional.complete ℝ E
  let π := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => E) i
  have hh : Sobolev.HasWeakDeriv volume U [axis i] f (fun x => classicalGradient f x i) :=
    Sobolev.hasWeakDeriv_of_contDiffOn (hf.of_le (by simp)) (axis i)
  have hc := classical_localSobolev ((smooth_gradient hf).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (degree α)))
  exact derivative_unique ((hh.append ((hc.partial (α := α) le_rfl).postcomp π)).perm
    (List.perm_append_comm.trans (coordinateDirections_step α i).symm))

theorem gradient_square (hf : ContDiffOn ℝ ∞ f U) (α : Index) :
    eLpNorm (derivative U α (classicalGradient f)) 2 (vol U) ^ 2 =
      ∑ i : Fin 3, eLpNorm (derivative U (α + unitIndex i) f) 2 (vol U) ^ 2 := by
  letI := FiniteDimensional.complete ℝ E
  let u := derivative U α (classicalGradient f)
  have hm : AEStronglyMeasurable u (vol U) :=
    ((classical_localSobolev ((smooth_gradient hf).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (degree α)))).partial_local le_rfl).aestronglyMeasurable
  have hc (i : Fin 3) : AEStronglyMeasurable (fun x => u x i) (vol U) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => E) i).continuous.comp_aestronglyMeasurable hm
  simp_rw [eLpNorm_two_sq]
  have he (i : Fin 3) :
      (∫⁻ x, ‖derivative U (α + unitIndex i) f x‖ₑ ^ 2 ∂vol U) =
        ∫⁻ x, ‖u x i‖ₑ^2 ∂vol U :=
    lintegral_congr_ae ((gradient_partial hf α i).mono fun _ h => congrArg (fun y => ‖y‖ₑ^2) h)
  simp_rw [he]
  rw [← lintegral_finsetSum' _ (fun i _ => (hc i).enorm.pow_const _)]
  refine lintegral_congr fun x => ?_
  simp only [u,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Sobolev.gradient_norm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem count_exact (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    unweightedNorm U m (classicalGradient f) ^ 2 =
      ∑ b : JetIndex (m+1) with 1 ≤ degree b.val,
        (multiplicity b.val : ℝ≥0∞) * eLpNorm (derivative U b.val f) 2 (vol U) ^ 2 := by
  rw [unweightedNorm_sq,unweightedSq]
  simp_rw [gradient_square hf]
  exact counted_sum m (fun α => eLpNorm (derivative U α f) 2 (vol U) ^ 2)

theorem count (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    let S := ∑ b : JetIndex (m+1) with 1 ≤ degree b.val,
      eLpNorm (derivative U b.val f) 2 (vol U) ^ 2
    S ≤ unweightedNorm U m (classicalGradient f) ^ 2 ∧
      unweightedNorm U m (classicalGradient f) ^ 2 ≤ 3*S := by
  dsimp only
  rw [count_exact hf,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun b hb => le_mul_of_one_le_left zero_le
    (by exact_mod_cast multiplicity_one (Finset.mem_filter.mp hb).2),
    Finset.sum_le_sum fun b _ => mul_le_mul_left (by exact_mod_cast multiplicity_le b.val) _⟩

end Curvature.WaveAtlas.Spatial
