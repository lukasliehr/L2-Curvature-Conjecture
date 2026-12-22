import Curvature.Optical.ParallelFrame.Coordinate.Initial

/-!
# A common mixed-norm comparison for the coordinate fields

For `st:fd096-1:frame-coordinate` the pointwise estimates are
uniform on the closed interval. In particular the density estimate
controls each individual time slice.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis)
open Sobolev (axis)

namespace ParallelFrame

def arrayCost (Λ : ℝ) :=
  (16*Λ + 4*Λ + 1 + 8*Λ) * gammaCost Λ + 4*√Λ*Λ + scalarCost Λ

def fieldCost (K₀ Λ : ℝ) := arrayCost Λ * (majorantCost K₀ Λ * K₀)
def coordinateCost (K₀ Λ : ℝ) := 1 + 2*√Λ + 7 * fieldCost K₀ Λ

theorem arrayCost_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < arrayCost Λ := by
  have := gammaCost_pos h
  have := scalarCost_pos h
  unfold arrayCost
  positivity

theorem fieldCost_pos {K₀ Λ : ℝ} (hK : 1 ≤ K₀) (h : 1 ≤ Λ) : 0 < fieldCost K₀ Λ := by
  have := arrayCost_pos h
  unfold fieldCost majorantCost weightCost
  positivity

theorem one_le_coordinateCost {K₀ Λ : ℝ} (hK : 1 ≤ K₀) (h : 1 ≤ Λ) :
    1 ≤ coordinateCost K₀ Λ := by
  have := fieldCost_pos hK h
  unfold coordinateCost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem arrayCost_bounds {Λ : ℝ} (h : 1 ≤ Λ) :
    16*Λ*gammaCost Λ ≤ arrayCost Λ ∧ 4*Λ*gammaCost Λ ≤ arrayCost Λ ∧
    gammaCost Λ ≤ arrayCost Λ ∧ 8*Λ*gammaCost Λ ≤ arrayCost Λ ∧
    4*√Λ*Λ ≤ arrayCost Λ ∧ scalarCost Λ ≤ arrayCost Λ := by
  have hg := gammaCost_pos h
  have hs := scalarCost_pos h
  have hp : 0 ≤ Λ * gammaCost Λ := by positivity
  have hq : 0 ≤ √Λ*Λ := by positivity
  unfold arrayCost
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hg,hs,hp,hq]

end ParallelFrame

namespace BroadFace

open ParallelFrame (gammaCost scalarCost majorantCost arrayCost fieldCost coordinateCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}
    {V : Type*} [NormedAddCommGroup V]

local notation "D" => ClosedData.cylinder 0 s X

theorem coordinateMajorant_continuous : Continuous H.coordinateMajorant := by
  have ht := left_mem_Icc.mpr H.time.1.le
  exact ((H.initialGradient_continuous.norm.add (RaySup.slice H.χ_continuous ht)).add
    (RaySup.slice H.frameDerivative_continuous ht)).add
      (ParallelFrame.ray_continuous H.time.1.le H.weight_continuous)

theorem plane_bound {f : X → V} {c : ℝ} (hc : c ≤ arrayCost Λ)
    (hf : ∀ x, ‖f x‖ ≤ c * H.coordinateMajorant x) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) := by
  rw [fieldCost,mul_assoc,mul_assoc,ENNReal.ofReal_mul (ParallelFrame.arrayCost_pos H.one_le).le]
  refine le_trans ?_ (mul_le_mul_right H.coordMajorant_bound _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (H.coordMajorant_nonneg x)]
  exact (hf x).trans (mul_le_mul_of_nonneg_right hc (H.coordMajorant_nonneg x))

theorem mixed_bound {f : ℝ × X → V} {c : ℝ} (hc : c ≤ arrayCost Λ)
    (hf : ∀ z ∈ D, ‖f z‖ ≤ c * H.coordinateMajorant z.2) :
    xt s 2 ⊤ f ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) := by
  rw [fieldCost,mul_assoc,mul_assoc,ENNReal.ofReal_mul (ParallelFrame.arrayCost_pos H.one_le).le]
  refine le_trans ?_ (mul_le_mul_right H.coordMajorant_bound _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    H.coordinateMajorant_continuous.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [enorm_eq_self,Real.enorm_of_nonneg (H.coordMajorant_nonneg x),
    ← ENNReal.ofReal_mul (ParallelFrame.arrayCost_pos H.one_le).le]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hf (t,x) (ClosedData.mem ht)).trans
    (mul_le_mul_of_nonneg_right hc (H.coordMajorant_nonneg x))

theorem metricGradient_bound :
    xt s 2 ⊤ H.metricGradient ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) := by
  have := H.one_le
  refine H.mixed_bound (ParallelFrame.arrayCost_bounds H.one_le).1 fun z hz => ?_
  rw [mul_assoc]
  exact (H.metricGradient_le hz).trans (mul_le_mul_of_nonneg_left
    (H.connectionArray_bound hz) (by positivity))

theorem densityGradient_size (hz : z ∈ D) :
    ‖H.densityGradient z‖ ≤ 4*Λ*gammaCost Λ * H.coordinateMajorant z.2 := by
  have := H.one_le
  rw [mul_assoc]
  exact (H.densityGradient_le z).trans (mul_le_mul_of_nonneg_left
    (H.connectionArray_bound hz) (by positivity))

theorem densityGradient_bound :
    xt s 2 ⊤ H.densityGradient ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) :=
  H.mixed_bound (ParallelFrame.arrayCost_bounds H.one_le).2.1 fun _ hz => H.densityGradient_size hz

theorem density_slice {t : ℝ} (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => H.densityGradient (t,x)) 2 volume ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) :=
  H.plane_bound (ParallelFrame.arrayCost_bounds H.one_le).2.1
    (fun x => H.densityGradient_size (z := (t,x)) (ClosedData.mem ht))

theorem connectionArray_mixed :
    xt s 2 ⊤ H.connectionArray ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) :=
  H.mixed_bound (ParallelFrame.arrayCost_bounds H.one_le).2.2.1 fun _ hz => H.connectionArray_bound hz

theorem coordGradient_bound (i : Fin 2) :
    xt s 2 ⊤ (H.coordGradient i) ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) := by
  have := H.one_le
  refine H.mixed_bound (ParallelFrame.arrayCost_bounds H.one_le).2.2.2.1 fun z hz => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ H.coordGradient i z from H.length_nonneg _ _),mul_assoc]
  exact (H.coordGradient_le hz i).trans (mul_le_mul_of_nonneg_left
    (H.connectionArray_bound hz) (by positivity))

theorem coordTime_bound (i : Fin 2) :
    xt s 2 ⊤ (H.coordTime i) ≤ ENNReal.ofReal (fieldCost K₀ Λ * η) := by
  have := H.one_le
  refine H.mixed_bound (ParallelFrame.arrayCost_bounds H.one_le).2.2.2.2.1 fun z hz => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ H.coordTime i z from H.length_nonneg _ _)]
  exact (H.coordTime_le hz i).trans
    ((mul_le_mul_of_nonneg_left (H.χ_bound hz) (by positivity)).trans_eq (by ring))

theorem initialScalar_bound (i j : Fin 2) :
    eLpNorm (fderiv ℝ (fun y => (H.P 0).g y (basis i) (H.frame 0 y j))) 2 volume ≤
      ENNReal.ofReal (fieldCost K₀ Λ * η) :=
  H.plane_bound (ParallelFrame.arrayCost_bounds H.one_le).2.2.2.2.2
    (fun x => H.initialScalar_le x i j)

end BroadFace
end Curvature.Optical
