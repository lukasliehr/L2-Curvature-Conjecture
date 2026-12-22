import Curvature.Elliptic.ReferenceChart.Classes
import Curvature.Calculus.BilinearCurves
import Mathlib.MeasureTheory.Function.Holder

/-!
# Bilinear maps on the reference chart

For `st:fd038-2:products` the pointwise bilinear map induces a
single continuous bilinear map on the spatial classes. Its action
on time paths keeps the same norm bound and uses within derivatives
at the two ends of the interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

theorem bilinear_products (he : p⁻¹ + q⁻¹ = r⁻¹) (M : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {K : ℝ} (hK : 0 ≤ K) (hM : ∀ x y, ‖M x y‖ ≤ K * ‖x‖ * ‖y‖) :
    ∃ B : L p E →L[ℝ] L q F →L[ℝ] L r G, ‖B‖ ≤ K ∧
      (∀ u v, ⇑(B u v) =ᵐ[volume] fun x => M (u x) (v x)) ∧
      (∀ {a b : ℝ} {u : ℝ → L p E} {v : ℝ → L q F},
        ContinuousOn u (Icc a b) → ContinuousOn v (Icc a b) →
        ContinuousOn (fun t => B (u t) (v t)) (Icc a b)) ∧
      ∀ {a b : ℝ} {u : ℝ → L p E} {v : ℝ → L q F},
        TimeRegular a b 1 u → TimeRegular a b 1 v →
        TimeRegular a b 1 (fun t => B (u t) (v t)) ∧
        ∀ t ∈ Icc a b, derivWithin (fun s => B (u s) (v s)) (Icc a b) t =
          B (derivWithin u (Icc a b) t) (v t) + B (u t) (derivWithin v (Icc a b) t) := by
  letI : ENNReal.HolderTriple p q r := ⟨he⟩
  let D := M.mkContinuous₂ K hM
  let B := D.holderL (volume : Measure Point) p q r
  have hb : ‖B‖ ≤ K := D.norm_holderL_le.trans (M.mkContinuous₂_norm_le hK hM)
  refine ⟨B,hb,fun u v => D.coeFn_holder (r := r) u v,?_,?_⟩
  · intro a b u v hu hv
    exact (B.continuous.comp_continuousOn hu).clm_apply hv
  intro a b u v hu hv
  have hn (x : L p E) (y : L q F) : ‖B x y‖ ≤ K * ‖x‖ * ‖y‖ :=
    (B.le_opNorm₂ x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨hc,hd⟩ := bilinear_curves hu.1 (D.holderₗ (volume : Measure Point) p q r) hn hu.2 hv.2
  exact ⟨⟨hu.1,hc⟩,hd⟩

end Curvature.Elliptic.ReferenceChart
