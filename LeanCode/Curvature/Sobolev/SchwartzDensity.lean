import Curvature.Sobolev.Hs
import Curvature.Sobolev.Cutoff

/-!
# Compact smooth approximation in the Schwartz topology

In `sc:fourier:plancherel` and `sc:fourier:hilbert-spaces`, the passage
from compact tests to Schwartz tests requires control of their derivatives.
We prove all Schwartz seminorms of the cutoff error tend to zero.
-/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiply by the fixed radial cutoff at scale `R`. -/
def truncateSchwartz (R : ℝ) : 𝓢(V, E) →L[ℝ] 𝓢(V, E) :=
  SchwartzMap.smulLeftCLM E (fun x ↦ cutoff (R⁻¹ • x))

theorem truncateSchwartz_apply (R : ℝ) (φ : 𝓢(V, E)) (x : V) :
    truncateSchwartz R φ x = cutoff (R⁻¹ • x) • φ x := by
  let L : V →L[ℝ] V := R⁻¹ • ContinuousLinearMap.id ℝ V
  have hc : (fun y : V ↦ cutoff (R⁻¹ • y)).HasTemperateGrowth :=
    (cutoff_compact.hasTemperateGrowth cutoff_smooth).comp L.hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply hc φ x

theorem truncateSchwartz_compact {R : ℝ} (hR : 0 < R) (φ : 𝓢(V, E)) :
    HasCompactSupport (truncateSchwartz R φ) := by
  have hc : HasCompactSupport (fun x : V ↦ cutoff (R⁻¹ • x)) :=
    cutoff_compact.comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
  refine hc.mono (Function.support_subset_iff'.mpr fun x hx ↦ ?_)
  rw [truncateSchwartz_apply, show cutoff (R⁻¹ • x) = 0 from Function.notMem_support.mp hx,
    zero_smul]

private theorem uniform_cutoff_deriv (i : ℕ) {R : ℝ} (hR : 1 ≤ R) (x : V) :
    ‖iteratedFDeriv ℝ i (fun y : V ↦ cutoff (R⁻¹ • y)) x‖ ≤
      SchwartzMap.seminorm ℝ 0 i
        ((cutoff_compact (V := V)).toSchwartzMap cutoff_smooth) := by
  let χ := (cutoff_compact (V := V)).toSchwartzMap cutoff_smooth
  have hd : ContDiff ℝ i (cutoff : V → ℝ) := χ.smooth i
  have hR' : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_le_one.trans hR)
  rw [iteratedFDeriv_comp_const_smul R⁻¹ hd]
  dsimp only
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hR']
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hR' (inv_le_one_of_one_le₀ hR))).trans
      (χ.norm_iteratedFDeriv_le_seminorm ℝ i (R⁻¹ • x))

private def cutoffBound (k n : ℕ) (φ : 𝓢(V, E)) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    SchwartzMap.seminorm ℝ 0 i ((cutoff_compact (V := V)).toSchwartzMap cutoff_smooth) *
    SchwartzMap.seminorm ℝ k (n - i) φ

private theorem truncate_bound (k n : ℕ) (φ : 𝓢(V, E)) {R : ℝ} (hR : 1 ≤ R) :
    SchwartzMap.seminorm ℝ k n (truncateSchwartz R φ) ≤ cutoffBound k n φ := by
  have hb : 0 ≤ cutoffBound k n φ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (apply_nonneg _ _)) (apply_nonneg _ _)
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ hb
  intro x
  have hc : ContDiff ℝ ∞ (fun y : V ↦ cutoff (R⁻¹ • y)) :=
    cutoff_smooth.comp (contDiff_const_smul _)
  rw [show (truncateSchwartz R φ : V → E) = _ from funext (truncateSchwartz_apply R φ)]
  have he := norm_iteratedFDeriv_smul_le hc (φ.smooth ⊤) x
    (n := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖x‖ ^ k)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (uniform_cutoff_deriv i hR x) (Nat.cast_nonneg _))
    (SchwartzMap.le_seminorm ℝ k (n - i) φ x) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

/-- One additional polynomial weight controls the entire error outside
the ball. In its interior the two germs coincide, including all derivatives. -/
theorem truncate_error_bound (k n : ℕ) (φ : 𝓢(V, E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      SchwartzMap.seminorm ℝ k n (truncateSchwartz R φ - φ) ≤ C / R := by
  let p := SchwartzMap.seminorm ℝ (k + 1) n (E := V) (F := E)
  let C := cutoffBound (k + 1) n φ + p φ
  have hC : 0 ≤ C := add_nonneg
    ((apply_nonneg _ _).trans (truncate_bound (k + 1) n φ (le_refl 1))) (apply_nonneg _ _)
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let u := truncateSchwartz R φ - φ
  have hp : p u ≤ C := (map_sub_le_add p _ _).trans
    (add_le_add_left (truncate_bound _ n φ hR) _)
  apply SchwartzMap.seminorm_le_bound ℝ k n u (div_nonneg hC hR'.le)
  intro x
  by_cases hx : ‖x‖ < R
  · have hh : (u : V → E) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [(isOpen_lt continuous_norm (continuous_const (y := R))).mem_nhds hx]
        with y hy
      change truncateSchwartz R φ y - φ y = 0
      rw [truncateSchwartz_apply, cutoff_scaled_one hR' (le_of_lt hy), one_smul, sub_self]
    rw [(hh.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero,
      mul_zero]
    exact div_nonneg hC hR'.le
  · rw [le_div_iff₀ hR', mul_right_comm]
    have hbound := SchwartzMap.le_seminorm ℝ (k + 1) n u x
    rw [pow_succ] at hbound
    exact ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (pow_nonneg (norm_nonneg _) k))
      (norm_nonneg _))).trans (hbound.trans hp)

theorem truncate_tendsto (φ : 𝓢(V, E)) :
    Tendsto (fun R : ℝ ↦ truncateSchwartz R φ) atTop (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℝ V E).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨C, _, hC⟩ := truncate_error_bound k n φ
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C / ε)] with R hR hh
  exact (hC R hR).trans_lt ((div_lt_iff₀ (zero_lt_one.trans_le hR)).mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hh))

theorem dense_compact_schwartz :
    Dense {φ : 𝓢(V, E) | HasCompactSupport φ} := by
  intro φ
  apply mem_closure_of_tendsto (truncate_tendsto φ)
  exact (eventually_gt_atTop 0).mono fun _ hR ↦ truncateSchwartz_compact hR φ

/-- `sc:fourier:hilbert-spaces` (b) for every real order. -/
theorem Hs.dense_compact_physical {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (s : ℝ) (d : ℕ) :
    Dense ((Hs.ofSchwartz s) '' {φ : 𝓢(Domain d, F) | HasCompactSupport φ}) := by
  intro f
  refine (Hs.dense_ofSchwartz (E := F) (d := d) s).induction_on f ?_ ?_
  · exact isClosed_closure
  · intro φ
    apply mem_closure_of_tendsto
      (((Hs.ofSchwartz s).continuous.tendsto φ).comp (truncate_tendsto φ))
    exact (eventually_gt_atTop 0).mono fun R hR ↦ ⟨_, truncateSchwartz_compact hR φ, rfl⟩

end Curvature.Sobolev
