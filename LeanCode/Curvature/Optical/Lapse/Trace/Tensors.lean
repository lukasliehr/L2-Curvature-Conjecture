import Curvature.Optical.Lapse.Pairing.Tensor
import Curvature.Optical.Lapse.Trace.Manifold
import Curvature.Optical.Lapse.Trace.Power

/-!
# Transverse integration of an arbitrary C¹ covariant tensor

For Lemma 75.9 (`st:first-optical:connection-lapse:trace`),
all slots of the original tensor are retained. The radial bound
is a contraction estimate on the new first covariant slot.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Lapse
open Harmonic (X volumeMeasure)
open Bel.Phase (Plane split)
open SpatialCap (Comparable)
open Tensor
open ChartData (plane velocity)
local notation "S" => 𝓘(ℝ,X)
local notation "I₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g) {x : M}
    {d : ℕ} {F : Field X M 0 d}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ X}
    {K m p : ℝ} (e : X ≃ₘ^∞⟮S,S⟯ M)

theorem insert_le (U : Tensor (TangentSpace S x) 0 (d+1)) (v : TangentSpace S x) :
    hg.tensorNorm (Tensor.insert 0 v U) ≤ √(g x v v) * hg.tensorNorm U := by
  obtain ⟨B,hB⟩ := hg.exists_ortho x
  have hn : 0 ≤ g x v v := (hB.squared v).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_sq_le_sq ?_ (by exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hg.covariant_square_ortho B hB,mul_pow,Real.sq_sqrt hn,hg.covariant_square_ortho B hB,
    DivCurl.sum_tuples_succ,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [insert_first]
  simp only [Basis.dualBasis_apply]
  change _ ≤ (g x).toBilinForm v v * _
  rw [hB.squared]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B.repr v j)
    (fun j => components B 0 (d+1) U (Fin.elim0,Fin.cons j I))

theorem square_regular (hF : RegularOn b 1 F univ) :
    ContMDiff S I₀ 1 (fun x => hg.tensorNorm (F x) ^ 2) := by
  simp only [Bochner.tensorNorm_sq]
  exact pair_C1 hg.toSmoothMetric hF hF

theorem square_bound (hF : RegularOn b 1 F univ) (x : M) (v : TangentSpace S x) :
    |mvfderiv S (fun y => hg.tensorNorm (F y)^2) x v| ≤
      2 * √(g x v v) * hg.tensorNorm (F x) *
        hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x) := by
  obtain ⟨B,hB⟩ := hg.exists_ortho x
  let A := covAt b hg.toSmoothMetric F x v
  have he (i j) : hg.flat x (B i) (B j) = if i = j then 1 else 0 := hB i j
  have hp : metricPair (hg.flat x) 0 d (F x) A = metricPair (hg.flat x) 0 d A (F x) := by
    rw [metricPair_ortho he,metricPair_ortho he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcs : |metricPair (hg.flat x) 0 d A (F x)| ≤ hg.tensorNorm A * hg.tensorNorm (F x) := by
    refine le_of_sq_le_sq ?_ (by exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs,mul_pow,Bochner.tensorNorm_sq,Bochner.tensorNorm_sq,metricPair_ortho he,
      metricPair_ortho he,metricPair_ortho he]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (components B 0 d A) (components B 0 d (F x))
  have hq : mvfderiv S (fun y => hg.tensorNorm (F y) ^ 2) x v =
      2 * metricPair (hg.flat x) 0 d A (F x) := by
    simp only [Bochner.tensorNorm_sq]
    rw [metricPair_derivative hg.toSmoothMetric hF hF,hp,two_mul]
  have hi := insert_le hg (covariantDerivative b hg.toSmoothMetric F x) v
  rw [covariantDerivative_insert] at hi
  rw [hq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (hcs.trans
    (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem tensor_trace (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x))
    (hF : RegularOn b 1 F univ) (hm : 2 ≤ m) (hp : 1 < p)
    (hi : MemLp (fun x => hg.tensorNorm (F x))
      (ENNReal.ofReal ((m-1)*(p/(p-1)))) (volumeMeasure hg))
    (hd : MemLp (fun x => hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x))
      (ENNReal.ofReal p) (volumeMeasure hg)) (v : ℝ) :
    (∫⁻ x, ‖hg.tensorNorm (F x)‖ₑ ^ m ∂ChartData.area hg e v) ≤
      ENNReal.ofReal m * ENNReal.ofReal K ^ 3 *
        eLpNorm (fun x => hg.tensorNorm (F x)) (ENNReal.ofReal ((m-1)*(p/(p-1))))
          (volumeMeasure hg) ^ (m-1) *
        eLpNorm (fun x => hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x))
          (ENNReal.ofReal p) (volumeMeasure hg) := by
  let f := fun x => hg.tensorNorm (F x)
  let A := fun x => hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x)
  have hf : Continuous f := by
    apply Continuous.congr ((square_regular hg hF).continuous.sqrt)
    exact fun _ => Real.sqrt_sq (Real.sqrt_nonneg _)
  have hΦ : Measurable (ChartData.Φ e) := e.continuous.measurable.comp split.continuous.measurable
  refine transverse hΦ hK (ChartData.volume_le hg e hK hc) (ChartData.area_le hg e hK hc)
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl) hm hf.measurable
    (fun _ => Real.sqrt_nonneg _) hi.2 hd.aestronglyMeasurable.aemeasurable ?_ v
  intro u
  let q := fun s => f (plane e s u) ^ 2
  have he : ContDiff ℝ 1 q :=
    (contMDiff_iff_contDiff.mp ((square_regular hg hF).comp (e.contMDiff.of_le (by simp)))).comp
      (split.contDiff.comp (contDiff_id.prodMk contDiff_const))
  refine ⟨deriv q,he.continuous_deriv le_rfl,fun t =>
    ⟨(he.differentiable one_ne_zero t).hasDerivAt,?_⟩⟩
  have ht := velocity_derivative e (square_regular hg hF) t u
  have hA : 0 ≤ A (plane e t u) := Real.sqrt_nonneg _
  have hb := square_bound hg hF (plane e t u) (velocity e t u)
  change |deriv q t| ≤ 2 * √K * f (plane e t u) * ‖A (plane e t u)‖
  rw [Real.norm_of_nonneg hA,show deriv q t = _ from ht]
  refine hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ChartData.velocity_bound e hc _ _)) (by norm_num))
      (Real.sqrt_nonneg _)) hA)

end Curvature.Optical.Lapse
