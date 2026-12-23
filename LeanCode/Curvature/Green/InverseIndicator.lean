import Curvature.Green.Truncation.SmallSet
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Pointwise bounds for the energy inverse of an indicator

Corollary 13.14 (`st:green:Lorentz-bound`). Pair the solution with the
normalized indicator of a level set. By symmetry this average is the
integral over the given set of a solution whose source has mass one,
so the small-set bound applies. The set is measurable for the
completed volume and it may be null.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal NNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ} {E : Set M}

omit [T2Space M] in
/-- The indicator of a set of finite volume is an admissible source. -/
theorem indicator_memLp (hE : NullMeasurableSet E (volumeMeasure hg))
    (hm : volumeMeasure hg E < ⊤) :
    MemLp (E.indicator fun _ => (1:ℝ)) (6/5) (volumeMeasure hg) := by
  obtain ⟨t,_,ht,he⟩ := hE.exists_measurable_superset_ae_eq
  exact (memLp_indicator_const (6/5) ht (1:ℝ)
    (.inr (by rw [measure_congr he]; exact hm.ne))).ae_eq (indicator_ae_eq_of_ae_eq_set he)

/-- The class of the indicator in the source space of the inverse. -/
def indicatorSource (hE : NullMeasurableSet E (volumeMeasure hg))
    (hm : volumeMeasure hg E < ⊤) : Source hg := (indicator_memLp hE hm).toLp _

omit [T2Space M] in
theorem indicatorSource_ae (hE : NullMeasurableSet E (volumeMeasure hg))
    (hm : volumeMeasure hg E < ⊤) :
    ⇑(indicatorSource hE hm) =ᵐ[volumeMeasure hg] E.indicator fun _ => (1:ℝ) :=
  (indicator_memLp hE hm).coeFn_toLp

omit [T2Space M] in
/-- The normalized indicator of a set of finite positive volume. -/
theorem exists_unitSource {D : Set M} (hD : MeasurableSet D) (hn : volumeMeasure hg D ≠ 0)
    (hf : volumeMeasure hg D < ⊤) :
    ∃ f : Source hg, UnitSource f ∧
      ⇑f =ᵐ[volumeMeasure hg] D.indicator fun _ => ((volumeMeasure hg).real D)⁻¹ := by
  have hp : 0 < (volumeMeasure hg).real D := ENNReal.toReal_pos hn hf.ne
  have hl : MemLp (D.indicator fun _ => ((volumeMeasure hg).real D)⁻¹) (6/5) (volumeMeasure hg) :=
    memLp_indicator_const (6/5) hD _ (.inr hf.ne)
  have he := hl.coeFn_toLp
  refine ⟨hl.toLp _,⟨?_,?_,?_⟩,he⟩
  · filter_upwards [he] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => (inv_pos.mpr hp).le) x
  · exact (integrable_congr he).mpr
      ((integrable_indicator_iff hD).mpr (integrableOn_const hf.ne))
  · rw [integral_congr_ae he,integral_indicator_const _ hD,smul_eq_mul,mul_inv_cancel₀ hp.ne']

variable (h : SobolevBound hg S)
include h

/-- The bound holds for every representative of the indicator class. -/
theorem inverse_indicator_of_ae {f : Source hg} (hE : NullMeasurableSet E (volumeMeasure hg))
    (hm : volumeMeasure hg E < ⊤)
    (hf : ⇑f =ᵐ[volumeMeasure hg] E.indicator fun _ => (1:ℝ)) :
    ∀ᵐ x ∂volumeMeasure hg, 0 ≤ (inverse h f).value x ∧
      (inverse h f).value x ≤ 3 / 2 * S ^ 2 * (volumeMeasure hg).real E ^ (2 / 3 : ℝ) := by
  have h₀ : ∀ᵐ x ∂volumeMeasure hg, 0 ≤ (inverse h f).value x := inverse_nonneg h (by
    filter_upwards [hf] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) x)
  have hc₀ : 0 ≤ 3 / 2 * S ^ 2 * (volumeMeasure hg).real E ^ (2 / 3 : ℝ) := by positivity
  refine h₀.and ((ae_le_const_iff_forall_gt_measure_zero _ _).mpr fun t ht => ?_)
  have ht₀ : 0 < t := hc₀.trans_lt ht
  have hD : MeasurableSet {x | t ≤ (inverse h f).value x} :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable
  have hD' : volumeMeasure hg {x | t ≤ (inverse h f).value x} < ⊤ := by
    refine (measure_mono fun x hx => ?_).trans_lt ((Lp.memLp (inverse h f).value).meas_ge_lt_top
      (by norm_num) (by norm_num) (ε := t.toNNReal) (Real.toNNReal_pos.mpr ht₀).ne')
    exact Real.toNNReal_le_iff_le_coe.mpr ((show t ≤ _ from hx).trans (le_abs_self _))
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := exists_unitSource hD hn hD'
  have hl : t ≤ ∫ x, k x * (inverse h f).value x ∂volumeMeasure hg := by
    have he : ∫ x, k x * t ∂volumeMeasure hg = t := by rw [integral_mul_const,hk.mass,one_mul]
    refine he.symm.trans_le (integral_mono_ae (hk.integrable.mul_const t)
      (rhs_pair h k (inverse h f) EventuallyEq.rfl EventuallyEq.rfl).1 ?_)
    filter_upwards [hk',hk.nonnegative] with x hx hp
    by_cases hxD : x ∈ {x | t ≤ (inverse h f).value x}
    · exact mul_le_mul_of_nonneg_left hxD hp
    · rw [indicator_of_notMem hxD] at hx
      simp [hx]
  have hr : ∫ x, f x * (inverse h k).value x ∂volumeMeasure hg ≤
      3 / 2 * S ^ 2 * (volumeMeasure hg).real E ^ (2 / 3 : ℝ) := by
    have he : ∫ x, f x * (inverse h k).value x ∂volumeMeasure hg =
        ∫ x in E, (inverse h k).value x ∂volumeMeasure hg := by
      rw [← integral_indicator₀ hE]
      refine integral_congr_ae ?_
      filter_upwards [hf] with x hx
      by_cases hxE : x ∈ E <;> simp [hx,hxE]
    rw [he]
    refine (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hc₀).mp ?_)
    rw [← Real.norm_eq_abs,ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact (inverse_small_set h hk EventuallyEq.rfl hm).2
  exact ((hl.trans_eq (inverse_symm h f k)).trans hr).not_gt ht

/-- The energy inverse of an indicator lies between zero and the
displayed multiple of the volume to the power two thirds. -/
theorem inverse_indicator (hE : NullMeasurableSet E (volumeMeasure hg))
    (hm : volumeMeasure hg E < ⊤) :
    ∀ᵐ x ∂volumeMeasure hg, 0 ≤ (inverse h (indicatorSource hE hm)).value x ∧
      (inverse h (indicatorSource hE hm)).value x ≤
        3 / 2 * S ^ 2 * (volumeMeasure hg).real E ^ (2 / 3 : ℝ) :=
  inverse_indicator_of_ae h hE hm (indicatorSource_ae hE hm)

end Curvature.Green
