import Curvature.Introduction.Development.EndCurvature.Analytic
import Curvature.Weighted.Anchored.Arrays
import Curvature.Introduction.Development.WindowMetric

/-!
# Weighted energy of the two chart arrays

For `st:fd208-1:end-curvature`, the full metric norm controls the
ordered Cartesian gradient and its weighted derivative. The analogous
second-form estimate needs no multiplicity factor.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development.EndCurvature
open Harmonic (X metricMatrix)
open Weighted (MemWeighted exterior vol weight weightedNorm normSq_coordinates weightedNorm_sq
  ordered_weight_comparison orderedAt powWeight_one powWeight_zero le_of_sq_eNorm)
open Weighted.ExteriorCutoff (local_all first_size zero_size)
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

local instance innerWeighted : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3

local notation "U" => exterior 1

private theorem to_matrix {m : ℕ} {δ C : ℝ} {a : X → EndChart.Array} {p : X → Mat 3}
    (hs : ContDiffOn ℝ ∞ p U) (he : ∀ x i j, p x i j = a x (i,j))
    (hm : MemWeighted U m δ a) (hc : (weightedNorm U m δ a).toReal ≤ C) :
    weightedNorm U m δ p ≤ ENNReal.ofReal C := by
  have heq : weightedNorm U m δ p ^ 2 = weightedNorm U m δ a ^ 2 := by
    rw [weightedNorm_sq, weightedNorm_sq, normSq_coordinates Weighted.Anchored.matrixBasis
      (local_all hs m), normSq_coordinates (EuclideanSpace.basisFun (Fin 3 × Fin 3) ℝ) hm.1]
    simp only [Weighted.Anchored.matrix_entry, he]
    simp only [Weighted.coordinate_apply, EuclideanSpace.basisFun_repr]
  refine (le_of_sq_eNorm heq.le).trans ?_
  rw [← ENNReal.ofReal_toReal hm.2.ne]
  exact ENNReal.ofReal_le_ofReal hc

theorem metric_energy {G : X → Mat 3} {C : ℝ}
    (hs : ContDiffOn ℝ ∞ G U)
    (hn : weightedNorm U 2 (-1/2) (G-1) ≤ ENNReal.ofReal C) :
    Energy (D₁ G) (2 * C) := by
  have hh : ContDiffOn ℝ ∞ (G-1) U := hs.sub contDiffOn_const
  have hb : orderedAt weight U 2 (-1/2) (G-1) ≤ ENNReal.ofReal (2 * C) := by
    refine (ordered_weight_comparison (local_all hh 2) (-1/2)).2.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hn
    rw [show (2:ℕ).factorial = 2 from rfl, Nat.cast_ofNat]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have he := Weighted.ExteriorMetric.ordered_sq hh
  simp only [Weighted.ExteriorCutoff.size, powWeight_zero, powWeight_one,
    Harmonic.Finish.D₁_sub_one, Harmonic.Finish.D₂_sub_one] at he
  refine ⟨Weighted.ExteriorCutoff.D₁_smooth hs, le_trans ?_ hb, le_trans ?_ hb⟩
  · apply le_of_sq_eNorm
    rw [he]
    exact le_add_right (le_add_left le_rfl)
  · have hd : (fun x => weight x • D₁ (D₁ G) x) =ᵐ[vol U] fun x => weight x • D₂ G x :=
      (ae_restrict_mem (exterior 1).isOpen.measurableSet).mono fun _ hx =>
        congrArg (weight _ • ·) (Harmonic.ExteriorChart.first_first hs hx)
    apply le_of_sq_eNorm
    rw [eLpNorm_congr_ae hd, he]
    exact le_add_left le_rfl

theorem second_energy {K : X → Mat 3} {C : ℝ} (hC : 0 ≤ C)
    (hs : ContDiffOn ℝ ∞ K U) (hn : weightedNorm U 1 (-3/2) K ≤ ENNReal.ofReal C) :
    Energy K (2 * C) := by
  have hb := (ordered_weight_comparison (local_all hs 1) (-3/2)).2
  rw [show (1:ℕ).factorial = 1 from rfl, Nat.cast_one, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hb
  have he : orderedAt weight U 1 (-3/2) K ^ 2 =
      Weighted.ExteriorCutoff.size U 0 K ^ 2 + Weighted.ExteriorCutoff.size U 1 (D₁ K) ^ 2 := by
    rw [orderedAt, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero,
      Fin.sum_univ_two, ← zero_size U 0 K, ← first_size hs]
    unfold Weighted.ExteriorCutoff.size Weighted.powWeight
    norm_num
    rfl
  simp only [Weighted.ExteriorCutoff.size, powWeight_zero, powWeight_one] at he
  have hh := hb.trans (hn.trans (ENNReal.ofReal_le_ofReal (by linarith : C ≤ 2 * C)))
  refine ⟨hs, le_trans ?_ hh, le_trans ?_ hh⟩
  · apply le_of_sq_eNorm
    rw [he]
    exact le_add_right le_rfl
  · apply le_of_sq_eNorm
    rw [he]
    exact le_add_left le_rfl

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M}

theorem chart_energy (c : EndChart M) (hg : IsRiemannian I g)
    (hk : ContDiffOn ℝ ∞ (metricMatrix c.chart k) c.chart.target)
    (hm : MemWeighted U 2 (-1/2) (c.metricArray g)) (hn : MemWeighted U 1 (-3/2) (c.array k))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : (weightedNorm U 2 (-1/2) (c.metricArray g)).toReal +
      (weightedNorm U 1 (-3/2) (c.array k)).toReal ≤ C) :
    Energy (D₁ (metricMatrix c.chart g)) (2*C) ∧ Energy (metricMatrix c.chart k) (2*C) := by
  have hs := Harmonic.smooth_metricMatrix hg c.atlas
  rw [c.target] at hs hk
  refine ⟨metric_energy hs (to_matrix (hs.sub contDiffOn_const) ?_ hm
    ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hb)),
    second_energy hC hk (to_matrix hk ?_ hn ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hb))⟩
  · intro x i j
    rw [Pi.sub_apply, Pi.one_apply, Matrix.sub_apply, Matrix.one_apply, c.metricArray_apply]
    rfl
  · intro x i j
    rw [c.array_apply]
    rfl

end Curvature.Development.EndCurvature
