import Curvature.Initial.PacketSobolev.Volume
import Curvature.Initial.PacketSobolev.Fourier

/-!
# From coordinate derivatives to operator bounds

For `st:scalar-assembly:selected-packet:words`, summation over the
three input axes is independent of the dimension of the array.
Use this for the area measure as well as both spatial measures.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketSobolev
open Angular (Sphere Space)
open PacketInput (Parameters Input H2real)
open DiagonalCaps (Geometry H1real)
open Sobolev (L2Class Hs axis)

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le (T : Space →L[ℝ] E) : ‖T‖ ≤ ∑ j, ‖T (axis j)‖ := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis x]
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem axes {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {A : ℝ≥0∞} (f : X → E) {F : Type*} [NormedAddCommGroup F]
    (g : Fin 3 → X → F) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (h : ∀ x, ‖f x‖ ≤ ∑ i, ‖g i x‖) (hb : ∀ i, eLpNorm (g i) p μ ≤ A) :
    eLpNorm f p μ ≤ 3 * A := by
  let G := fun i x => ‖g i x‖
  refine le_trans (b := eLpNorm (∑ i, G i) p μ) (eLpNorm_mono fun x => ?_) ?_
  · rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact h x
  refine (eLpNorm_sum_le (f := G) (fun i _ => (hg i).norm) hp).trans ?_
  refine le_trans (b := ∑ _ : Fin 3, A) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  rw [show G i = (fun x => ‖g i x‖) from rfl,eLpNorm_norm]
  exact hb i

end Operator

section Derivatives
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Space → E}

theorem part_smooth (hs : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (part f j) :=
  (hs.fderiv_right (by simp)).clm_apply contDiff_const

theorem second_le (hs : ContDiff ℝ ∞ f) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ∑ i, ‖fderiv ℝ (part f i) x‖ := by
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [Finset.sum_mul]
  refine (norm_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : fderiv ℝ (part f i) x y = fderiv ℝ (fderiv ℝ f) x y (axis i) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis i)).fderiv y
  rw [← he]
  exact ContinuousLinearMap.le_opNorm _ y

end Derivatives

end Curvature.Initial.PacketSobolev
