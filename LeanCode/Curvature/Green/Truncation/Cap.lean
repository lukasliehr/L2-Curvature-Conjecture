import Curvature.Green.Inverse.Basic

/-!
# Sign and truncated energy of the inverse

In `st:green:truncation-bounds`, test the equation first with the
negative part and then with the upper truncation. The latter keeps
the differential on the equality set.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

structure UnitSource (f : Source hg) : Prop where
  nonnegative : ∀ᵐ x ∂volumeMeasure hg, 0 ≤ f x
  integrable : Integrable f (volumeMeasure hg)
  mass : (∫ x, f x ∂volumeMeasure hg) = 1

variable {h : SobolevBound hg S} {f : Source hg}

theorem value_sub (u v : Space h) :
    ⇑(u-v).value =ᵐ[volumeMeasure hg] fun x => u.value x - v.value x := by
  change ⇑(EnergySpace.valueL _ (u-v)) =ᵐ[volumeMeasure hg] _
  rw [map_sub]
  exact Lp.coeFn_sub _ _

theorem differential_sub (u v : Space h) :
    ⇑(u-v).differential =ᵐ[volumeMeasure hg] fun x => u.differential x - v.differential x := by
  change ⇑(EnergySpace.differentialL _ (u-v)) =ᵐ[volumeMeasure hg] _
  rw [map_sub]
  exact Lp.coeFn_sub _ _

theorem norm_sq_of_indicator (u v : Space h) {D : Set M}
    (hd : ⇑v.differential =ᵐ[volumeMeasure hg] D.indicator u.differential) :
    ‖v‖ ^ 2 = ⟪u,v⟫ := by
  rw [← real_inner_self_eq_norm_sq,EnergySpace.inner_eq,EnergySpace.inner_eq]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  by_cases hm : x ∈ D <;> simp [hx,hm]

theorem cap (u : Space h) {U : M → ℝ} (hu : ⇑u.value =ᵐ[volumeMeasure hg] U)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ v : Space h, ⇑v.value =ᵐ[volumeMeasure hg] (fun x => min (U x) a) ∧
      ⇑v.differential =ᵐ[volumeMeasure hg] {x | U x ≤ a}.indicator u.differential := by
  obtain ⟨w,hw,hd⟩ := (u.truncation hu EventuallyEq.rfl ha).2
  refine ⟨u-w,?_,?_⟩
  · filter_upwards [value_sub u w,hu,hw] with x hx hy hz
    rw [hx,hy,hz]
    rcases le_total (U x) a with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]
  filter_upwards [differential_sub u w,hd] with x hx hy
  by_cases h : U x ≤ a
  · simp [hx,hy,h,not_lt.mpr h]
  · simp [hx,hy,h,lt_of_not_ge h]

variable (h)

theorem inverse_nonneg (hf : ∀ᵐ x ∂volumeMeasure hg, 0 ≤ f x) :
    ∀ᵐ x ∂volumeMeasure hg, 0 ≤ (inverse h f).value x := by
  let u := inverse h f
  obtain ⟨v,hv,hd⟩ := (u.truncation EventuallyEq.rfl EventuallyEq.rfl (le_refl 0)).1
  have hn : ‖v‖ ^ 2 ≤ 0 := by
    rw [norm_sq_of_indicator u v hd,inverse_pair]
    apply integral_nonpos_of_ae
    filter_upwards [hf,hv] with x hx hy
    exact mul_nonpos_of_nonneg_of_nonpos hx (hy.trans_le (min_le_right _ _))
  have hz : v.value = 0 := by
    have hz' : ‖v‖ = 0 := by nlinarith
    exact norm_le_zero_iff.mp (v.sobolev.trans (by rw [hz',mul_zero]))
  have hv₀ := Lp.coeFn_zero ℝ 6 (volumeMeasure hg)
  rw [hz] at hv
  filter_upwards [hv₀,hv] with x hx hy
  exact (hx.symm.trans hy).trans_le (min_le_left _ _)

theorem inverse_truncation (hf : UnitSource f)
    {U : M → ℝ} (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U) {a : ℝ} (ha : 0 ≤ a) :
    ∃ v : Space h, ⇑v.value =ᵐ[volumeMeasure hg] (fun x => min (U x) a) ∧
      ⇑v.differential =ᵐ[volumeMeasure hg]
        {x | U x ≤ a}.indicator (inverse h f).differential ∧ ‖v.differential‖ ^ 2 ≤ a := by
  obtain ⟨v,hv,hd⟩ := cap (inverse h f) hu ha
  refine ⟨v,hv,hd,?_⟩
  rw [v.norm_differential,norm_sq_of_indicator _ _ hd,inverse_pair]
  have hi := (rhs_pair h f v EventuallyEq.rfl EventuallyEq.rfl).1
  refine (integral_mono_ae hi (hf.integrable.mul_const a) ?_).trans ?_
  · filter_upwards [hf.nonnegative,hv] with x hx hy
    exact mul_le_mul_of_nonneg_left (hy.trans_le (min_le_right _ _)) hx
  · rw [integral_mul_const,hf.mass,one_mul]

end Curvature.Green
