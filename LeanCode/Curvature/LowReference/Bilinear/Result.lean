import Curvature.LowReference.Bilinear.Distortion
import Curvature.LowReference.Prefix.Curvature

/-!
# Regional curvature work and normal distortion

Lemma `st:fd180-2:regional`. On a prefix let all entries of the potential B have radial data on
`[0,S]` in the sense of Definition `st:fm178-1:signed-data`, with the sum `P_B` of their budgets,
and let `e_rem` be the norm of the remainder `A - curl B` in `L²_t L^∞`. With one fixed number C
`Φ'₁₃(S) ≤ ∫_𝓜 |∑_{ij} Q_{ij00}k^{ij}| dV ≤ C(P_B + e_rem)m²` and `D(s) ≤ C √s (P_B + e_rem)` for
all `0 ≤ s ≤ S`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

universe u

namespace Strategy

/-- The supremum over regions is at most the absolute integral over the slab. -/
theorem Slab.trilinearSup_le (S : Slab.{u}) (O : Set (Set S.M)) :
    S.trilinearSup O ≤ ∫⁻ p, ‖S.trilinear p‖ₑ ∂S.dM := by
  by_cases h : ∫⁻ p, ‖S.trilinear p‖ₑ ∂S.dM = ⊤
  · rw [h]
    exact le_top
  have hi : Integrable S.trilinear S.dM :=
    ⟨S.trilinear_continuous.aestronglyMeasurable,lt_top_iff_ne_top.mpr h⟩
  rw [Slab.trilinearSup,if_pos hi]
  exact iSup₂_le fun Ω _ =>
    (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)

/-- The quantity `Φ'₁₃(s)` is at most the absolute integral over the whole slab. -/
theorem Slab.Φ_b13_le (S : Slab.{u}) (𝒯 : S.Convention) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) :
    S.Φ 𝒯 .b13' h₀ hs ≤ ∫⁻ p, ‖S.trilinear p‖ₑ ∂S.dM := by
  refine ((S.restrict h₀ hs).trilinearSup_le _).trans ?_
  refine (lintegral_congr fun p => congrArg (‖·‖ₑ) (S.restrict_trilinear h₀ hs p)).trans_le ?_
  exact (S.integral_inc h₀ hs S.trilinear_continuous.enorm.measurable).trans_le
    (setLIntegral_le_lintegral _ _)

namespace Provisional

open Bel (ChartPoint)
open Optical.Lapse
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- A null lapse close to one bounds the slope of the phase by two. -/
theorem PhasePair.slope_le_two {S : ℝ} {B : Framed S} (Q : PhasePair B)
    (σ : Optical.NormalData.Sign) (θ : Angular.Sphere) {q : B.times × Angular.Space}
    (h : |(Q.strichartz σ).b q θ - 1| ≤ 1/128) : Q.slope σ θ (incl q) ≤ 2 := by
  have hz : incl q ∈ slab S := incl_mem_slab q
  have hs : Coarea.slope A B.field (cutClock B.times) (Q.phase σ θ ∘ incl) q =
      Q.slope σ θ (incl q) := slope_length (Q.phase_diff σ θ hz)
  have hb : (Q.strichartz σ).b q θ = (Q.slope σ θ (incl q))⁻¹ := congrArg Inv.inv hs
  have hp := Q.slope_pos σ θ hz
  rw [hb,abs_le] at h
  have h₁ : (1/2:ℝ) ≤ (Q.slope σ θ (incl q))⁻¹ := by linarith [h.1]
  rw [le_inv_comm₀ (by norm_num) hp] at h₁
  exact h₁.trans (by norm_num)

/-- The integral of the curvature work over the labels as an iterated integral. -/
theorem Geometry.belSecond_volume {S d : ℝ} (G : Geometry S d) :
    ∫⁻ z, ‖G.belSecond z‖ₑ ∂G.dV = ∫⁻ t in Icc 0 S, ∫⁻ x,
      ENNReal.ofReal (G.n (t,x)) * ‖G.belSecond (t,x)‖ₑ ∂G.leaf t := by
  have hc : ContinuousOn G.belSecond (slab S) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (G.belArray_smooth i.succ j.succ 0 0).continuousOn.mul (G.kk_smooth i j).continuousOn
  exact G.metricFamily.lintegral_dV G.lapse_borel
    (continuousOn_iff_continuous_restrict.mp hc.enorm).measurable

end Provisional
end Strategy

namespace NormalRecord

open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.NormalData (Sign)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The fixed constant of the lemma. -/
def regionalConstant : ℝ := 12 * Real.pi

theorem one_le_regionalConstant : 1 ≤ regionalConstant := by
  have := Real.pi_gt_three
  rw [regionalConstant]
  linarith

namespace Prefix

variable {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)

/-- The slopes of the phases are at most two. -/
theorem slope_two (σ : Sign) (θ : Angular.Sphere) {z : ChartPoint} (hz : z ∈ slab N.record.S) :
    N.record.phases.slope σ θ z ≤ 2 :=
  N.record.phases.slope_le_two σ θ (q := (⟨z.1,hz.1⟩,z.2)) (N.optical.null_lapse σ _ θ)

theorem field_comparison : N.record.datum.geometry.toFields.Comparison 2 where
  toMetricFamily := N.record.datum.framed.metricFamily
  one := one_le_two
  smooth_n := N.record.datum.framed.smooth_n
  comparison := N.record.comparison_two
  lapse := N.record.outputs.lapse

/-- The absolute integral W in the labels. -/
theorem trilinearIntegral_eq : N.trilinearIntegral =
    ∫⁻ z, ‖N.record.datum.geometry.belSecond z‖ₑ ∂N.record.datum.geometry.dV := by
  refine Eq.trans ?_ N.record.datum.geometry.belSecond_volume.symm
  refine (N.record.lintegral_volume
    N.record.datum.R.S.trilinear_continuous.enorm.measurable).trans ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun x => ?_
  rw [mul_comm]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (N.record.datum.framed.n (t,x)) * ‖r‖ₑ)
    (N.record.datum.R.S.framed_trilinear N.record.datum.R.label ⟨ht,mem_univ _⟩)

end Prefix

/-- **Lemma** `st:fd180-2:regional`. The constant is a fixed number, the budgets are the numbers
`p_U` of the entries, and the values are in `[0,∞]`, so that `e_rem` may also be infinite. -/
theorem regional_curvature {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (X : ∀ a : Fin 3 × Pair, N.record.datum.geometry.RadialData (N.record.potentials a)) :
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b13') ≤ N.trilinearIntegral ∧
    N.trilinearIntegral ≤ ENNReal.ofReal regionalConstant *
      (ENNReal.ofReal (∑ a, (X a).budget) + N.record.remainderNorm) *
        ENNReal.ofReal ((M*ε)^2) ∧
    ∀ s ∈ Icc 0 N.record.S, N.record.distortion s ≤ ENNReal.ofReal (regionalConstant * √s) *
      (ENNReal.ofReal (∑ a, (X a).budget) + N.record.remainderNorm) := by
  let G := N.record.datum.geometry
  let P : ℝ≥0∞ := ENNReal.ofReal (∑ a, (X a).budget)
  let e : ℝ≥0∞ := N.record.remainderNorm
  have hC := one_le_regionalConstant
  have hC₀ : 0 ≤ regionalConstant := zero_le_one.trans hC
  have hC₁ : 1 ≤ ENNReal.ofReal regionalConstant := ENNReal.one_le_ofReal.mpr hC
  have hm : 0 ≤ M*ε := N.record.q.m_pos.le
  have hW : ∀ a, ContDiffOn ℝ ∞ (N.record.potentials a) (slab N.record.S) :=
    N.record.potential_labels
  have hb : ∀ σ θ, ∀ z ∈ slab N.record.S, G.phases.slope σ θ z ≤ 2 :=
    fun σ θ z hz => N.slope_two σ θ hz
  refine ⟨N.record.datum.R.S.Φ_b13_le _ _ _,?_,fun s hs => ?_⟩
  · rw [N.trilinearIntegral_eq]
    refine (G.work_bound hW X N.field_comparison hb N.record.datum.bounds).trans ?_
    have h₁ : ENNReal.ofReal √N.record.S ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr N.record.length.2)
    have h₂ : ENNReal.ofReal (4 * Real.pi) ≤ ENNReal.ofReal regionalConstant :=
      ENNReal.ofReal_le_ofReal (by rw [regionalConstant]; linarith [Real.pi_pos])
    calc _ ≤ 1 * ENNReal.ofReal (M*ε) * (ENNReal.ofReal regionalConstant *
            ENNReal.ofReal (M*ε) * P + ENNReal.ofReal regionalConstant *
              ENNReal.ofReal (M*ε) * e) := by
          refine mul_le_mul' (mul_le_mul_left h₁ _) (add_le_add
            (mul_le_mul_left (mul_le_mul_left h₂ _) _) (mul_le_mul_left ?_ _))
          exact le_mul_of_one_le_left' hC₁
      _ = _ := by
          rw [ENNReal.ofReal_pow hm]
          ring
  · refine iSup_le fun x => ?_
    have hI : Icc 0 s ⊆ Icc 0 N.record.S := Icc_subset_Icc_right hs.2
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_))
      ((G.line_second hW X hb hs x).trans ?_)
    · exact congrArg ENNReal.ofReal ((N.record.rate_eq (hI ht) x).trans
        (congrArg (_ * ·) (N.record.datum.framed.K_eq (hI ht) x)))
    · rw [mul_add]
      refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hC

/-- With a finite remainder the curvature work is integrable over the whole slab. -/
theorem regional_finite {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (X : ∀ a : Fin 3 × Pair, N.record.datum.geometry.RadialData (N.record.potentials a))
    (he : N.record.remainderNorm < ⊤) : N.trilinearIntegral < ⊤ ∧
      Integrable N.record.datum.R.S.trilinear N.record.datum.R.S.dM := by
  have h : N.trilinearIntegral < ⊤ := (regional_curvature N X).2.1.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,he⟩)) ENNReal.ofReal_lt_top)
  exact ⟨h,N.record.datum.R.S.trilinear_continuous.aestronglyMeasurable,h⟩

end NormalRecord
end Curvature
