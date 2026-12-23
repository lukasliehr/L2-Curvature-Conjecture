import Curvature.ProductSlab.ArraySix
import Curvature.ProductSlab.Mixed
import Curvature.Strategy.Framed.Estimates.Budget
import Curvature.Strategy.PrefixWaves.Lengths
import Curvature.Strategy.Provisional.Ordinary.LapseBounds

/-!
# The coefficient bound on a labelled prefix

For `st:fd152-2:wave-norms`. The lengths of all lowered entries are `√2` times those of the
independent entries, also after differentiation of the entries. The bounds (B3) and (B4) give the
norms of A and `d_eA` and four norms of `A₀`, in the same leaf measures and in the same time
measure. The tensor lemma for the arrays gives the `L⁶` norms on every slice with the constant
`C₆ = √2·(4/√3)Λ^{3/2}`, which also bounds the `L³` norm of A by interpolation. Together with the
lapse bound this estimates the full coefficient sum by `(3C₆ + 2√2 + C)m`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open GlobalChart (sobolevFactor)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Lapse (slab)
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window)
open Provisional
open Strichartz.FixedFace (fullCoefficientSize full_lengths spatialFull)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The constant `C₆ = √2·(4/√3)Λ^{3/2}`. -/
def sixConstant (Λ : ℝ) : ℝ := √2 * sobolevFactor Λ

theorem sqrt_two_le {Λ : ℝ} (hΛ : 1 ≤ Λ) : √2 ≤ sixConstant Λ :=
  le_mul_of_one_le_right (Real.sqrt_nonneg _) (ReferenceLapse.one_le_sobolev hΛ)

section Factor

variable {S d : ℝ} {G : Geometry S d} {ι : Type*} [Fintype ι] {U : ι → Event → ℝ}
    {f : G.labelled.full.J × Space → ℝ} (h : ∀ q, f q = √2 * len U (incl q))
include h

theorem norm_full (p : ℝ≥0∞) (r : G.labelled.full.J) : G.labelled.norm G.labelled.full p f r ≤
    ENNReal.ofReal √2 * G.leafNorm r.val p U := by
  rw [← labelled_norm G G.labelled.full (f := fun q => len U (incl q)) (fun _ => rfl) p r]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) p
  change ‖f (r,x)‖ ≤ √2 * ‖len U (incl (r,x))‖
  rw [h,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem mixed_full (q p : ℝ≥0∞) : G.labelled.mixed G.labelled.full q p f ≤
    ENNReal.ofReal √2 * G.mixed q p U := by
  rw [← labelled_mixed G (f := fun q => len U (incl q)) (fun _ => rfl) q p]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := (√2).toNNReal)
    (Eventually.of_forall fun r => ?_) q
  exact (norm_full h p r).trans_eq (congrArg (ENNReal.ofReal √2 * ·)
    (labelled_norm G G.labelled.full (f := fun q => len U (incl q)) (fun _ => rfl) p r).symm)

end Factor

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ C : ℝ}
    {z : Sizes} {I : ProvisionalData P D hs S d z}

/-- The sixth norms of the arrays on every slice. -/
theorem leaf_six (hc : Compared I.toFramed Λ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    I.leafNorm t 6 I.pairs ≤ ENNReal.ofReal (sobolevFactor Λ * z.m) ∧
      I.leafNorm t 6 I.pairs₀ ≤ ENNReal.ofReal (sobolevFactor Λ * z.m) := by
  have hb := I.normalData.slice_bounds ht
  have hΛ := hc.one_le
  have h₀ : 0 ≤ sobolevFactor Λ :=
    zero_le_one.trans (ReferenceLapse.one_le_sobolev hΛ)
  have hm : MetricWeights.Comparable (I.leafMetric t) Λ := fun x v => hc (t,x) ⟨ht,mem_univ _⟩ v
  constructor
  · refine (I.array_sobolev I.pairs_smooth ht hΛ hm (.inl (hb.spatial.trans_lt
      ENNReal.ofReal_lt_top))).trans ((mul_le_mul_right hb.d_spatial _).trans_eq ?_)
    exact (ENNReal.ofReal_mul h₀).symm
  · refine (I.array_sobolev I.pairs₀_smooth ht hΛ hm (.inr (hb.temporal.trans_lt
      ENNReal.ofReal_lt_top))).trans ((mul_le_mul_right hb.d_temporal _).trans_eq ?_)
    exact (ENNReal.ofReal_mul h₀).symm

theorem leaf_three (hc : Compared I.toFramed Λ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    I.leafNorm t 3 I.pairs ≤ ENNReal.ofReal (sobolevFactor Λ * z.m) := by
  have hm : Measurable fun x : Space => ‖√(∑ a, I.pairs a (t,x) ^ 2)‖ :=
    (Optical.Lapse.Framed.len_continuous (U := I.pairs) I.pairs_smooth ht).norm.measurable
  refine (ProductSlab.norm_between hm (by norm_num) (by norm_num)).trans
    (max_le ?_ (leaf_six hc ht).1)
  refine (I.normalData.slice_bounds ht).spatial.trans (ENNReal.ofReal_le_ofReal ?_)
  exact le_mul_of_one_le_left z.m_mem.1.le (ReferenceLapse.one_le_sobolev hc.one_le)

/-- A slice norm of all entries which is bounded at every time. -/
theorem time_six {ι : Type*} [Fintype ι] {U : ι → Event → ℝ}
    {f : I.labelled.full.J × Space → ℝ} (h : ∀ q, f q = √2 * len U (incl q)) {p : ℝ≥0∞}
    (hU : ∀ t ∈ Icc 0 S, I.leafNorm t p U ≤ ENNReal.ofReal (sobolevFactor Λ * z.m)) :
    ProductSlab.Framed.timeNorm I.labelled.full ⊤ (I.labelled.norm I.labelled.full p f) ≤
      ENNReal.ofReal (sixConstant Λ * z.m) := by
  refine ProductSlab.Framed.timeNorm_le I.time fun r => ?_
  refine (norm_full h p r).trans ((mul_le_mul_right (hU r.val r.property) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),sixConstant,mul_assoc]

/-- The essential supremum of a sum of slice norms. -/
theorem timeNorm_add {S : ℝ} {W : Window S} (F G : W.J → ℝ≥0∞) :
    ProductSlab.Framed.timeNorm W ⊤ (fun r => F r + G r) ≤
      ProductSlab.Framed.timeNorm W ⊤ F + ProductSlab.Framed.timeNorm W ⊤ G := by
  unfold ProductSlab.Framed.timeNorm
  simp only [eLpNorm_exponent_top]
  exact eLpNormEssSup_add_le

/-- The sum of the coefficient norms for all lowered entries. -/
theorem coefficient_bound (hc : Compared I.toFramed Λ) (hL : LapseBounds I.toGeometry C z.m) :
    fullCoefficientSize I.labelled.toFramed I.labelled.full ≤
      ENNReal.ofReal ((3 * sixConstant Λ + 2 * √2 + C) * z.m) := by
  have hF := fun q => full_lengths (I.labelled.setting I.labelled.full) q
  have h₁ := fun q => (hF q).1.trans
    (congrArg (√2 * ·) (spatialLen_eq I.toGeometry I.labelled.full q))
  have h₂ := fun q => (hF q).2.1.trans
    (congrArg (√2 * ·) (spatialGradLen_eq I.toGeometry I.labelled.full q))
  have h₃ := fun q => (hF q).2.2.1.trans
    (congrArg (√2 * ·) (temporalLen_eq I.toGeometry I.labelled.full q))
  have h₄ := fun q => (hF q).2.2.2.1.trans
    (congrArg (√2 * ·) (temporalGradLen_eq I.toGeometry I.labelled.full q))
  have h₅ := fun q => (hF q).2.2.2.2.trans
    (congrArg (√2 * ·) (temporalTimeLen_eq I.toGeometry I.labelled.full q))
  have b₃ := I.normalData.spatial
  have b₄ : I.mixed ⊤ 4 I.pairs₀ + I.mixed ⊤ 2 (I.d I.pairs₀) + I.mixed 2 ⊤ I.pairs₀ +
      I.mixed 2 (42/13) (I.dt I.pairs₀) ≤ ENNReal.ofReal z.m := by
    refine le_trans ?_ I.bounds.b4
    refine le_trans (add_le_add_left ?_ _) le_self_add
    exact le_self_add.trans le_self_add
  have bL := (le_self_add (a := I.mixed ⊤ 3 (I.ds (Real.log ∘ I.n)) +
    I.mixed ⊤ ⊤ (I.ds (Real.log ∘ I.n)) + I.mixed ⊤ 2 (I.ds (I.dT I.n)))).trans hL.ambient
  have t₁ := (timeNorm_add (W := I.labelled.full) _ _).trans (add_le_add
    ((timeNorm_add (W := I.labelled.full) _ _).trans (add_le_add (mixed_full h₁ ⊤ 2)
      (time_six h₁ fun t ht => leaf_three hc ht)))
        (time_six h₁ fun t ht => (leaf_six hc ht).1))
  have t₃ := (timeNorm_add (W := I.labelled.full) _ _).trans (add_le_add (mixed_full h₃ ⊤ 4)
    (time_six h₃ fun t ht => (leaf_six hc ht).2))
  have t₇ := (timeNorm_add (W := I.labelled.full) _ _).trans (add_le_add
    (labelled_mixed I.toGeometry (lapseLen_eq I.toGeometry I.labelled.full) ⊤ 3).le
      (labelled_mixed I.toGeometry (lapseLen_eq I.toGeometry I.labelled.full) ⊤ ⊤).le)
  have t₈ := (labelled_mixed I.toGeometry (rateLen_eq I.toGeometry I.labelled.full) ⊤ 2).le
  have hs : 0 ≤ √2 := Real.sqrt_nonneg _
  have h₆ : 0 ≤ sixConstant Λ := hs.trans (sqrt_two_le hc.one_le)
  have hm : 0 ≤ z.m := z.m_mem.1.le
  have hC : 0 ≤ C := zero_le_one.trans hL.one
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add t₁ (mixed_full h₂ ⊤ 2)) t₃) (mixed_full h₄ ⊤ 2)) (mixed_full h₃ 2 ⊤))
      (mixed_full h₅ 2 (42/13))) t₇) t₈).trans ?_
  have hb := add_le_add (add_le_add (mul_le_mul_right b₃ (ENNReal.ofReal √2))
    (mul_le_mul_right b₄ (ENNReal.ofReal √2))) bL
  have hr : ENNReal.ofReal ((3 * sixConstant Λ + 2 * √2 + C) * z.m) =
      3 * ENNReal.ofReal (sixConstant Λ * z.m) + (ENNReal.ofReal √2 * ENNReal.ofReal z.m +
        ENNReal.ofReal √2 * ENNReal.ofReal z.m + ENNReal.ofReal (C * z.m)) := by
    rw [← ENNReal.ofReal_mul hs,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (3:ℝ≥0∞) = ENNReal.ofReal 3 from (ENNReal.ofReal_ofNat 3).symm,
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hr]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl hb)
  change _ = 3 * ENNReal.ofReal (sixConstant Λ * z.m) + (ENNReal.ofReal √2 *
    (I.mixed ⊤ 2 I.pairs + I.mixed ⊤ 2 (I.d I.pairs)) + _ + _)
  ring

end Curvature.Strategy.PrefixWaves
