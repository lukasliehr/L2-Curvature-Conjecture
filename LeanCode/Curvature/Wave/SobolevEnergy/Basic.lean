import Curvature.Sobolev.RealSobolev
import Curvature.Wave.System.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multiplication on spatial classes

For `st:wave:sobolev-energy`, use bounded continuous operator fields
for the supremum topology and the real Fourier completion for the
spatial Sobolev spaces. Time derivatives are within the given interval.
-/

open Filter MeasureTheory Set Metric
open scoped BoundedContinuousFunction
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
open Sobolev

abbrev L (d q : ℕ) := L2Class d (Eucl q)
abbrev H (d q : ℕ) (s : ℝ) := Hs.realSpace s d (Eucl q)
abbrev Coeff (d q : ℕ) := Eucl d →ᵇ Operator q

variable {d q : ℕ}

/-- A derivative which is continuous in the supremum norm differentiates
the curve in that norm, including at the endpoints. -/
theorem hasDerivWithinAt_bounded {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {a b : ℝ → X →ᵇ E}
    (hi : Convex ℝ I) (hb : ContinuousOn b I)
    (hd : ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => a s x) (b t x) I t) {t : ℝ}
    (ht : t ∈ I) : HasDerivWithinAt a (b t) I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.continuousWithinAt_iff.mp (hb t ht) ε hε
  let J := ball t δ ∩ I
  have hc : Convex ℝ J := (convex_ball _ _).inter hi
  have htJ : t ∈ J := ⟨mem_ball_self hδ, ht⟩
  have hn : J ∈ 𝓝[I] t := Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hn] with s hs
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  have hdiff (u) (hu : u ∈ J) :
      HasDerivWithinAt (fun v => a v x - (v-t) • b t x) (b u x - b t x) J u := by
    have hl := ((hasDerivAt_id u).sub_const t).smul_const (b t x)
    rw [one_smul] at hl
    exact ((hd u hu.2 x).mono inter_subset_right).sub hl.hasDerivWithinAt
  have hb' (u) (hu : u ∈ J) : ‖b u x - b t x‖ ≤ ε := by
    have hv := (he hu.2 hu.1).le
    rw [dist_eq_norm] at hv
    exact ((b u - b t).norm_coe_le_norm x).trans hv
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => b u x - b t x) hdiff hb' htJ hs
  change ‖a s x - a t x - (s-t) • b t x‖ ≤ ε * ‖s-t‖
  simpa only [sub_self, zero_smul, sub_zero, sub_right_comm (a s x) _ (a t x)] using h

private def coeffLp : Coeff d q →L[ℝ] Lp (Operator q) ⊤ (volume : Measure (Eucl d)) := by
  let F : Coeff d q →ₗ[ℝ] Lp (Operator q) ⊤ (volume : Measure (Eucl d)) :=
    { toFun := fun a => a.memLp_top.toLp a
      map_add' := fun a b => (a.memLp_top.toLp_add b.memLp_top)
      map_smul' := fun c a => a.memLp_top.toLp_const_smul c }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Coeff d q)
    (F := Lp (Operator q) ⊤ (volume : Measure (Eucl d))) F 1 fun a => ?_
  rw [one_mul]
  have ha : (F a : Eucl d → Operator q) =ᵐ[volume] a := (a.memLp_top (μ := volume)).coeFn_toLp
  rw [Lp.norm_def, eLpNorm_exponent_top]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg a)
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ha] with x hx
  rw [hx]
  exact a.norm_coe_le_norm x

/-- Operator-field multiplication, continuous both in the field and the
real square-integrable class. -/
def multiply : Coeff d q →L[ℝ] L d q →L[ℝ] L d q :=
  ((ContinuousLinearMap.id ℝ (Operator q)).holderL volume ⊤ 2 2).comp coeffLp

theorem multiply_ae (A : Coeff d q) (u : L d q) :
    (multiply A u : Eucl d → Eucl q) =ᵐ[volume] fun x => A x (u x) := by
  have ha : (coeffLp A : Eucl d → Operator q) =ᵐ[volume] A := (A.memLp_top (μ := volume)).coeFn_toLp
  refine ((ContinuousLinearMap.id ℝ (Operator q)).coeFn_holder (r := 2) (coeffLp A) u).trans ?_
  filter_upwards [ha] with x hx
  rw [hx]
  rfl

theorem multiply_norm_le (A : Coeff d q) : ‖multiply A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u =>
    Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [multiply_ae A u] with x hx
  rw [hx]
  exact ((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))

theorem multiply_symmetric {A : Coeff d q} (hs : ∀ x, IsSelfAdjoint (A x)) (u v : L d q) :
    ⟪multiply A u, v⟫ = ⟪u, multiply A v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae A u, multiply_ae A v] with x hu hv
  rw [hu,hv]
  exact (hs x).isSymmetric _ _

end Curvature.Wave
