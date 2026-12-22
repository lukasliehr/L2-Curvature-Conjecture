import Curvature.Optical.ParallelFrame.Coordinate.Estimates

/-!
# Coordinate derivatives of the transported metric

Lemma 72.10 (`st:fd096-1:frame-coordinate`). The time connection is
`H.sectionData` with the actual compatibility and comparison of
the transported metric. The coordinate fields, density derivatives
on every slice and initial scalar gradients satisfy the bounds in
(P4). A single constant covers their sums and the mixed estimates.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X time slab xt)
open Sharp.Frame (basis)
open Sharp.Frame.SlabField (coordinate)
open ParallelFrame (fieldCost fieldCost_pos coordinateCost one_le_coordinateCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

theorem coordinate_fields :
    H.coordinateSize ≤ ENNReal.ofReal ((7 * fieldCost K₀ Λ) * η) := by
  rw [coordinateSize,Fin.sum_univ_two]
  refine (add_le_add (add_le_add (add_le_add H.metricGradient_bound H.densityGradient_bound)
    H.connectionArray_mixed) (add_le_add
      (add_le_add (H.coordGradient_bound 0) (H.coordTime_bound 0))
      (add_le_add (H.coordGradient_bound 1) (H.coordTime_bound 1)))).trans_eq ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7),ENNReal.ofReal_ofNat]
  ring

theorem coordinate_sup : H.coordinateSup ≤ ENNReal.ofReal (2*√Λ) := by
  have hh (i : Fin 2) : eLpNorm (H.length (coordinate i)) ⊤ (slab s) ≤ ENNReal.ofReal (√Λ) := by
    refine eLpNormEssSup_le_of_ae_bound ((RaySup.mem_strip s).mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (H.length_nonneg _ _)]
    exact H.coordinate_le hz i
  rw [coordinateSup,Fin.sum_univ_two,two_mul,ENNReal.ofReal_add (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)]
  exact add_le_add (hh 0) (hh 1)

theorem initial_scalars : H.initialScalars ≤ ENNReal.ofReal ((4 * fieldCost K₀ Λ)*η) := by
  simp only [initialScalars,Fin.sum_univ_two]
  refine (add_le_add (add_le_add (H.initialScalar_bound 0 0) (H.initialScalar_bound 0 1))
    (add_le_add (H.initialScalar_bound 1 0) (H.initialScalar_bound 1 1))).trans_eq ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  ring

theorem coordinate_bound : H.coordinateSize ≤ ENNReal.ofReal (coordinateCost K₀ Λ * η) :=
  H.coordinate_fields.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) H.size.1.le))

theorem density_bound {t : ℝ} (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => H.densityGradient (t,x)) 2 volume ≤ ENNReal.ofReal (coordinateCost K₀ Λ) := by
  have hh := fieldCost_pos H.one_le_K₀ H.one_le
  refine (H.density_slice ht).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right hh.le H.size.2).trans ?_))
  unfold coordinateCost
  linarith only [hh,Real.sqrt_nonneg Λ]

theorem coordinate_vectors :
    H.coordinateSup + ∑ i, (xt s 2 ⊤ (H.coordGradient i) + xt s 2 ⊤ (H.coordTime i)) ≤
      ENNReal.ofReal (coordinateCost K₀ Λ) := by
  have hh := fieldCost_pos H.one_le_K₀ H.one_le
  refine (add_le_add H.coordinate_sup (le_add_self.trans H.coordinate_fields)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) H.size.1.le)]
  apply ENNReal.ofReal_le_ofReal
  unfold coordinateCost
  linarith only [mul_le_of_le_one_right hh.le H.size.2]

theorem initial_bound_scalars : H.initialScalars ≤ ENNReal.ofReal (coordinateCost K₀ Λ) := by
  have hh := fieldCost_pos H.one_le_K₀ H.one_le
  refine H.initial_scalars.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold coordinateCost
  linarith only [mul_le_of_le_one_right hh.le H.size.2,hh,Real.sqrt_nonneg Λ]

theorem frame_coordinate (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s η h : ℝ} (H : BroadFace s η h K₀ Λ E M),
      H.coordinateSize ≤ ENNReal.ofReal (C * η) ∧
      (∀ t ∈ Icc 0 s, eLpNorm (fun x => H.densityGradient (t,x)) 2 volume ≤ ENNReal.ofReal C) ∧
      H.coordinateSup + ∑ i, (xt s 2 ⊤ (H.coordGradient i) + xt s 2 ⊤ (H.coordTime i)) ≤
        ENNReal.ofReal C ∧
      H.initialScalars ≤ ENNReal.ofReal C :=
  ⟨coordinateCost K₀ Λ,one_le_coordinateCost hK hΛ,fun H =>
    ⟨H.coordinate_bound,fun _ => H.density_bound,H.coordinate_vectors,H.initial_bound_scalars⟩⟩

end Curvature.Optical.BroadFace
