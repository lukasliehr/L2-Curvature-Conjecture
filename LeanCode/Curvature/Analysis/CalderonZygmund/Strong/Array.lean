import Curvature.Analysis.CalderonZygmund.Strong.Realization
import Curvature.Analysis.CalderonZygmund.Newton.Multiplier
import Curvature.Analysis.ExtendedNorm

/-!
# The nine Hessian entries and three Riesz transforms

For Theorem 11.20(ii) and (iii) (`sc:cz:Lp`), first bound the
Euclidean length by the sum of the nine entry lengths, then take
the Lᵖ norm. The compact smooth case uses the same class through
the L² multiplier identity.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Strong

theorem norm_pack_le (f : Fin 3 → Fin 3 → X → ℂ) (x : X) :
    ‖pack f x‖ ≤ ∑ k : Fin 3 × Fin 3, ‖f k.1 k.2 x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (U : Fin 3 → Fin 3 → LP p →L[ℂ] LP p) (V : Fin 3 → LP p →L[ℂ] LP p)

theorem nine (hu : ∀ i j, ‖U i j‖ ≤ c p) (f : LP p) :
    eLpNorm (pack (fun i j => U i j f)) (ENNReal.ofReal p) volume ≤
      9 * (ENNReal.ofReal (c p) * ‖f‖ₑ) := by
  refine (eLpNorm_mono_real (norm_pack_le _)).trans ?_
  refine (Sequence.extended_triangle volume Fact.out Finset.univ
    (fun k : Fin 3 × Fin 3 => fun x => ‖U k.1 k.2 f x‖)
    (fun k _ => (Lp.stronglyMeasurable _).measurable.norm)).trans ?_
  calc
    _ ≤ ∑ _k : Fin 3 × Fin 3, (ENNReal.ofReal (c p) * ‖f‖ₑ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [eLpNorm_norm]
      exact enorm_bound (hu _ _) f
    _ = _ := by simp [nsmul_eq_mul]

theorem three (hv : ∀ i, ‖V i‖ ≤ c p) (f : LP p) :
    (∑ i, ‖V i f‖ₑ) ≤ 3 * (ENNReal.ofReal (c p) * ‖f‖ₑ) := by
  calc
    _ ≤ ∑ _i : Fin 3, (ENNReal.ofReal (c p) * ‖f‖ₑ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Lp.enorm_def]
      exact enorm_bound (hv i) f
    _ = _ := by simp [nsmul_eq_mul]

theorem aggregate (hu : ∀ i j, ‖U i j‖ ≤ c p) (hv : ∀ i, ‖V i‖ ≤ c p) (f : LP p) :
    eLpNorm (pack (fun i j => U i j f)) (ENNReal.ofReal p) volume +
      (∑ i, ‖V i f‖ₑ) ≤ ENNReal.ofReal (C p) * ‖f‖ₑ := by
  refine (add_le_add (nine U hu f) (three V hv f)).trans_eq ?_
  rw [C,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12),ENNReal.ofReal_ofNat]
  ring

theorem transfer (hu : ∀ i j, Agrees (T i j) (U i j)) {u : X → ℂ}
    (hf : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)
    (f : LP p) (he : ⇑f =ᵐ[volume] laplacian u) :
    pack (fun i j => U i j f) =ᵐ[volume] hessian u := by
  have hh (i j) : ⇑(U i j f) =ᵐ[volume] D i (D j u) := by
    have H := hu i j f _ (he.trans (laplacian_mem hf hk).coeFn_toLp.symm)
    rw [T_laplacian i j hf hk] at H
    exact H.trans (hessian_mem i j hf hk).coeFn_toLp
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))] with x hx
  exact PiLp.ext fun k => hx k.1 k.2

end Strong
end Curvature.Elliptic.CZ
