import Curvature.Harmonic.Exterior.Low.Norms
import Curvature.Harmonic.Finish.Coefficient.Gradient

/-!
# First and second ordered arrays

Identify the first array as a new field, including the correspondence
of its derivative with both ordered slots of the Hessian. All statements
are local on the given open set.

See `st:fd019-4:weighted-low`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (MemWeighted MemSobolev LocalSobolev Region vol weightedNorm exterior ordered
  orderedAt ordered_weak ordered_weight_comparison weight weight_ge_one)
open LimitNotation (classicalArray)
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω V : Region} {q j : ℕ} {u : X → E}

theorem first_smooth (hs : ContDiffOn ℝ ∞ u Ω) : ContDiffOn ℝ ∞ (D₁ u) Ω :=
  (contDiffOn_piLp 2).mpr fun i =>
    (hs.fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := Sobolev.axis i))

theorem first_first (hs : ContDiffOn ℝ ∞ u Ω) {x : X} (hx : x ∈ Ω) :
    D₁ (D₁ u) x = D₂ u x := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  have hd := ((first_smooth hs).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => E) j
  have he := DFunLike.congr_fun (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv (Sobolev.axis i)
  exact he.symm.trans (Extension.Ball.Density.H_apply (hs.contDiffAt (Ω.isOpen.mem_nhds hx))
    (Sobolev.axis i) (Sobolev.axis j))

variable [CompleteSpace E]

theorem hnorm_eq_hSize (hs : ContDiffOn ℝ ∞ u Ω) (q : ℕ) :
    hnorm Ω q u = LimitNotation.hSize Ω q u := by
  have he : hnorm Ω q u ^ 2 = LimitNotation.hSize Ω q u ^ 2 := by
    rw [hnorm_classical_sq hs,LimitNotation.hSize,one_div,
      ← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
    exact Fin.sum_univ_eq_sum_range (fun j => eLpNorm (classicalArray j u) 2 (vol Ω) ^ 2) _
  exact le_antisymm (Weighted.le_of_sq_eNorm he.le) (Weighted.le_of_sq_eNorm he.ge)

theorem hnorm_mono (hs : ContDiffOn ℝ ∞ u Ω) (hv : V ≤ Ω) (hj : j ≤ q) :
    hnorm V j u ≤ hnorm Ω q u := by
  rw [hnorm_eq_hSize (hs.mono hv),hnorm_eq_hSize hs,LimitNotation.hSize,LimitNotation.hSize]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact (Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ zero_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hv)) _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
        (fun _ _ _ => zero_le))

theorem hnorm_one_sq (hs : ContDiffOn ℝ ∞ u Ω) :
    hnorm Ω 1 u ^ 2 = eLpNorm u 2 (vol Ω) ^ 2 + eLpNorm (D₁ u) 2 (vol Ω) ^ 2 := by
  have h₀ : eLpNorm (classicalArray 0 u) 2 (vol Ω) = eLpNorm u 2 (vol Ω) :=
    eLpNorm_congr_norm_ae (.of_forall (LimitNotation.classicalArray_zero u))
  have h₁ : eLpNorm (classicalArray 1 u) 2 (vol Ω) = eLpNorm (D₁ u) 2 (vol Ω) :=
    eLpNorm_congr_norm_ae (.of_forall (Finish.classical_first u))
  rw [hnorm_classical_sq hs,Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) h₀) (congrArg (· ^ 2) h₁)

theorem hnorm_first_sq (hs : ContDiffOn ℝ ∞ u Ω) :
    hnorm Ω 1 (D₁ u) ^ 2 = eLpNorm (D₁ u) 2 (vol Ω) ^ 2 + eLpNorm (D₂ u) 2 (vol Ω) ^ 2 := by
  rw [hnorm_one_sq (first_smooth hs),eLpNorm_congr_ae
    (show D₁ (D₁ u) =ᵐ[vol Ω] D₂ u from
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => first_first hs hx)]

end Curvature.Harmonic.ExteriorChart
