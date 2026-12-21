import Curvature.Heat.TimeProduct
import Curvature.Sobolev.Gradient

/-!
# Bounded real Fourier forms for the initial trace

Lemma 4.48 (`st:fourier:slab-initial`). The frequency factor is
the minimum of the exact square-root weight and an integer cutoff.
The bound on an H¹ input is independent of that cutoff.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions Real RealInnerProductSpace
noncomputable section

namespace Curvature.Fourier.TimeSlices.Trace
open Sobolev (L2Class Hs Domain weight weight_pos)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance 50] InnerProductSpace.complexToReal

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false


def trunc (m : ℕ) (ξ : Domain d) : ℝ := min (m:ℝ) (weight ξ)

theorem trunc_nonneg (m : ℕ) (ξ : Domain d) : 0 ≤ trunc m ξ :=
  le_min (Nat.cast_nonneg _) (weight_pos _).le

theorem trunc_mem (d m : ℕ) : MemLp (trunc (d := d) m) ⊤ volume := by
  have hc : Continuous (trunc (d := d) m) := continuous_const.min Sobolev.continuous_weight
  refine memLp_top_of_bound hc.aestronglyMeasurable m (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (trunc_nonneg ..)]
  exact min_le_left _ _

def mult (m : ℕ) : L2Class d E →L[ℝ] L2Class d E :=
  (ContinuousLinearMap.lsmul ℝ (E := E) ℝ).holderL volume ⊤ 2 2 ((trunc_mem d m).toLp _)

omit [CompleteSpace E] in
theorem mult_ae (m : ℕ) (u : L2Class d E) :
    ⇑(mult m u) =ᵐ[volume] fun ξ => trunc m ξ • u ξ := by
  let c := (trunc_mem d m).toLp _
  have he : ⇑(mult m u) =ᵐ[volume] fun ξ => c ξ • u ξ :=
    (ContinuousLinearMap.lsmul ℝ (E := E) ℝ).coeFn_holder (r := 2) c u
  filter_upwards [he,(trunc_mem d m).coeFn_toLp] with ξ hξ hc
  change c ξ = _ at hc
  rw [hξ,hc]

def transform : L2Class d E →L[ℝ] L2Class d E :=
  (Lp.fourierTransformₗᵢ (Domain d) E).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

def form (m : ℕ) : L2Class d E →L[ℝ] L2Class d E →L[ℝ] ℝ :=
  (((innerSL ℝ).comp ((mult m).comp transform)).flip.comp transform).flip

theorem form_apply (m : ℕ) (u v : L2Class d E) :
    form m u v = ⟪mult m (𝓕 u), (𝓕 v : L2Class d E)⟫ := rfl

theorem form_eq (m : ℕ) (u v : L2Class d E) :
    form m u v = ∫ ξ, trunc m ξ * ⟪(𝓕 u : L2Class d E) ξ, (𝓕 v : L2Class d E) ξ⟫ := by
  rw [form_apply,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mult_ae m (𝓕 u : L2Class d E)] with ξ hξ
  rw [hξ,real_inner_smul_left]

theorem symmetric (m : ℕ) (u v : L2Class d E) : form m u v = form m v u := by
  rw [form_eq,form_eq]
  exact integral_congr_ae (.of_forall fun _ => congrArg (_ * ·) (real_inner_comm ..))

theorem diagonal (m : ℕ) (u : L2Class d E) :
    form m u u = ∫ ξ, trunc m ξ * ‖(𝓕 u : L2Class d E) ξ‖^2 := by
  simp only [form_eq,real_inner_self_eq_norm_sq]

theorem diagonal_integrable (m : ℕ) (u : L2Class d E) :
    Integrable (fun ξ => trunc m ξ * ‖(𝓕 u : L2Class d E) ξ‖^2) volume := by
  refine ((Sobolev.l2_sq_integrable (𝓕 u : L2Class d E)).smul_of_top_right
    (trunc_mem d m))

theorem mult_bound (m : ℕ) (u : Hs 1 d E) :
    ‖mult m (𝓕 (Hs.physical zero_le_one u))‖ ≤ ‖u‖ := by
  change _ ≤ ‖u.stored‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mult_ae m (𝓕 (Hs.physical zero_le_one u) : L2Class d E),
    Hs.fourier_physical zero_le_one u] with ξ hξ he
  rw [hξ,he,← u.recover,Real.rpow_one,norm_smul,norm_smul,
    Real.norm_of_nonneg (trunc_nonneg ..),Real.norm_of_nonneg (weight_pos _).le]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

theorem form_bound (m : ℕ) (u : Hs 1 d E) (v : L2Class d E) :
    |form m (Hs.physical zero_le_one u) v| ≤ ‖u‖ * ‖v‖ := by
  rw [form_apply]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul (mult_bound m u)
    (Lp.norm_fourier_eq v).le (norm_nonneg _) (norm_nonneg _))

end Curvature.Fourier.TimeSlices.Trace
