import Curvature.LeafHessian.Compact
import Curvature.LeafHessian.Equation
import Curvature.ReferenceLapse.Low.Cutoff

/-!
# Uniform norms of the cutoffs and of the cut sources

For `st:a25-leaf-inverse:hessians`. The cutoffs `χ_ρ = b(x/ρ)` in the global chart have
`|dχ_ρ| ≤ C/ρ` on a set of volume at most `C ρ³`. Therefore `‖dχ_ρ‖_q` is uniformly bounded for
`ρ ≥ 1` and `3 ≤ q ≤ ∞`. The divergence estimate bounds the derivatives of `χ_ρ du` by the
cut source. The cut quantities are equal to the original ones near each point for large `ρ`, so
Fatou removes the cutoff.
-/

open Filter MeasureTheory Metric Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Elliptic.Flat (margin)
open Elliptic.ReferenceLapse (Background.L₁ Background.cutoff_bounds)
open GlobalChart (metric)
open Green (Covector covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse
open MetricWeights (Comparable)
open ReferenceLapse (cutoff cutoff_smooth cutoff_range cutoff_compact cutoff_one cutoff_zero
  cutoff_deriv ball_measure)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The volume factor `27 · 2^{3/2} |B₁|` of the balls that contain the supports. -/
def volumeCost : ℝ := 2^(3/2:ℝ) * volume.real (ball (0 : X) 1) * 27

theorem volumeCost_nonneg : 0 ≤ volumeCost := by unfold volumeCost; positivity

/-- The uniform bound of `‖dχ_ρ‖_q`. -/
def cutoffCost : ℝ := (1 + volumeCost) * (√2 * Background.L₁)

theorem cutoffCost_nonneg : 0 ≤ cutoffCost := by
  have h₁ := volumeCost_nonneg
  have h₂ := Background.cutoff_bounds.1.trans' zero_le_one
  unfold cutoffCost
  positivity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (F : Frame g) (hg : IsRiemannian I g)
    {γ : ℝ} {u χ : M → ℝ}

theorem cutoff_norm (hc : Comparable (metric g z) 2) {ρ : ℝ} (hρ : 1 ≤ ρ) {q : ℝ≥0∞}
    (hq : 3 ≤ q) : eLpNorm (covectorLength g (mvfderiv I (cutoff z ρ))) q (volumeMeasure hg) ≤
      ENNReal.ofReal cutoffCost := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hL := Background.cutoff_bounds.1.trans' zero_le_one
  have hV := volumeCost_nonneg
  set S : Set M := {p | ‖z p‖ < 3*ρ} with hS
  have hs : Function.support (covectorLength g (mvfderiv I (cutoff z ρ))) ⊆ S := by
    refine Function.support_subset_iff'.mpr fun x hx => ?_
    have hx' : 3*ρ ≤ ‖z x‖ := not_lt.mp hx
    have ho : IsOpen {y : M | 2*ρ < ‖z y‖} := isOpen_lt continuous_const z.continuous.norm
    have hz : cutoff z ρ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds (show 2*ρ < ‖z x‖ by linarith)] with y hy
      exact cutoff_zero z hρ₀ (le_of_lt hy)
    have he : mvfderiv I (cutoff z ρ) x = 0 :=
      (hz.mfderiv_eq («I» := I) (I' := ℝ₀)).trans (mvfderiv_const («I» := I) (0 : ℝ))
    simp [covectorLength,he]
  rw [← eLpNorm_restrict_eq_of_support_subset hs]
  have hb : ∀ᵐ x ∂(volumeMeasure hg).restrict S,
      ‖covectorLength g (mvfderiv I (cutoff z ρ)) x‖ ≤ √2 * Background.L₁ / ρ :=
    .of_forall fun x => by
      rw [Real.norm_of_nonneg (Frame.length_nonneg _ _),length_differential hg]
      exact cutoff_deriv z hg one_le_two hc hρ₀ x
  refine (eLpNorm_le_of_ae_bound hb).trans ?_
  rw [Measure.restrict_apply_univ]
  have hm : volumeMeasure hg S ≤ ENNReal.ofReal ((1 + volumeCost) * ρ^3) := by
    refine (ball_measure z hg one_le_two hc (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₃ : 0 ≤ ρ^3 := by positivity
    have he : (2:ℝ)^(3/2:ℝ) * volume.real (ball (0 : X) 1) * (3*ρ)^3 = volumeCost * ρ^3 := by
      unfold volumeCost
      ring
    rw [he]
    nlinarith
  have hr₀ : (0:ℝ) ≤ q.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hr : q.toReal⁻¹ ≤ 1/3 := by
    rcases eq_or_ne q ⊤ with rfl | ht
    · norm_num
    have h₃ : 3 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht hq
    rw [one_div]
    exact inv_anti₀ (by norm_num) h₃
  have h₁ : (1:ℝ) ≤ (1 + volumeCost) * ρ^3 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hV) (one_le_pow₀ hρ)
  have h₂ : ((1 + volumeCost) * ρ^3) ^ q.toReal⁻¹ ≤ (1 + volumeCost) * ρ := by
    refine (Real.rpow_le_rpow_of_exponent_le h₁ hr).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast ρ 3,
      ← Real.rpow_mul hρ₀.le]
    norm_num
    refine mul_le_mul_of_nonneg_right ?_ hρ₀.le
    exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hV)
      (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hm hr₀) _).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₀,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_)
  unfold cutoffCost
  field_simp

/-- Hölder's inequality for continuous functions. -/
theorem product_norm {a b : M → ℝ} (ha : Continuous a) (hb : Continuous b) (p q r : ℝ≥0∞)
    [ENNReal.HolderTriple p q r] : eLpNorm (fun x => a x * b x) r (volumeMeasure hg) ≤
      eLpNorm a p (volumeMeasure hg) * eLpNorm b q (volumeMeasure hg) := by
  rw [show (fun x => a x * b x) = a • b from rfl]
  exact eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) (μ := volumeMeasure hg)
    hb.aestronglyMeasurable ha.aestronglyMeasurable

section Second

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include hg in
theorem secondSize_le (r : Fin 3 → Covector M) (x : M) :
    F.secondSize r x ≤ ∑ j, covectorLength g (r j) x := by
  have h₀ (j : Fin 3) : 0 ≤ covectorLength g (r j) x := Frame.length_nonneg _ _
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun j _ => h₀ j,?_⟩
  rw [Finset.sum_comm]
  simp only [← F.length_sq hg]
  simp only [Fin.sum_univ_three]
  nlinarith [mul_nonneg (h₀ 0) (h₀ 1),mul_nonneg (h₀ 0) (h₀ 2),mul_nonneg (h₀ 1) (h₀ 2)]

/-- The size of the array `(e_i (χ e_j u))`. -/
def cutSecond (χ u : M → ℝ) (x : M) : ℝ :=
  F.secondSize (fun j => mvfderiv I (cutDerivative F χ u j)) x

variable (hu : ContMDiff I ℝ₀ ∞ u) (hχ : ContMDiff I ℝ₀ ∞ χ) (hk : HasCompactSupport χ)
include hu hχ

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include hg in
theorem cutSecond_continuous : Continuous (cutSecond F χ u) := by
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (along_smooth F hg (cutDerivative_smooth F hg hu hχ j) i).continuous.pow 2

include hk

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M] hu hχ in
theorem cutSecond_support : HasCompactSupport (cutSecond F χ u) := by
  refine hk.mono' (Function.support_subset_iff'.mpr fun x hx => ?_)
  have hz (j : Fin 3) : cutDerivative F χ u j =ᶠ[𝓝 x] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy => by
      change χ y * _ = 0
      rw [show χ y = 0 from hy,zero_mul]
  have h (i j : Fin 3) : F.component (mvfderiv I (cutDerivative F χ u j)) i x = 0 :=
    along_zero F (hz j) i
  simp [cutSecond,Frame.secondSize,h]

variable [T2Space M]

/-- The norm of the derivatives of `χ du` in terms of the cut source. -/
theorem cutSecond_norm (hc : Comparable (metric g z) 2) (hγ : γ ≤ margin)
    (hm : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ) {p : ℝ≥0∞}
    (hp : p = 3/2 ∨ p = 2 ∨ p = 3) : eLpNorm (cutSecond F χ u) p (volumeMeasure hg) ≤
      ENNReal.ofReal (135 * compactCost) * eLpNorm (cutSource F hg χ u) p (volumeMeasure hg) := by
  have hp₁ : 1 ≤ p := by
    rcases hp with rfl | rfl | rfl
    · rw [← ofReal_three_halves]
      exact ENNReal.one_le_ofReal.mpr (by norm_num)
    · norm_num
    · norm_num
  have hC := compactCost_ge_one.trans' zero_le_one
  have hv (j : Fin 3) := cutDerivative_smooth F hg hu hχ j
  have hl (j : Fin 3) := length_continuous hg (hv j)
  have h₁ (j : Fin 3) : eLpNorm (covectorLength g (mvfderiv I (cutDerivative F χ u j))) p
      (volumeMeasure hg) ≤ ENNReal.ofReal compactCost * (ENNReal.ofReal 45 *
        eLpNorm (cutSource F hg χ u) p (volumeMeasure hg)) := by
    refine (compact_estimate z F hg hc hγ hm (hv j) hk.mul_right (fluxField_continuous F hg hv j)
      (fluxField_support F hg hk (fun i x hx => by rw [cutDerivative,hx,zero_mul]) j)
      (flux_equation F hg hv j) hp).trans (mul_le_mul_right ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    exact (cut_flux_le F hg hu hχ j x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have h₂ : eLpNorm (cutSecond F χ u) p (volumeMeasure hg) ≤
      eLpNorm (∑ j, covectorLength g (mvfderiv I (cutDerivative F χ u j))) p
        (volumeMeasure hg) := eLpNorm_mono fun x => by
    rw [Real.norm_of_nonneg (show 0 ≤ cutSecond F χ u x from F.secondSize_nonneg _ _),
      Finset.sum_apply]
    exact (secondSize_le F hg _ x).trans (le_abs_self _)
  refine h₂.trans ((eLpNorm_sum_le (fun j _ => (hl j).aestronglyMeasurable) hp₁).trans
    ((Finset.sum_le_sum fun j _ => h₁ j).trans (le_of_eq ?_)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← mul_assoc,
    show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by rw [ENNReal.ofReal_ofNat]; rfl,
    ← ENNReal.ofReal_mul zero_le_three,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end Second

section Limit

/-- The quantity `|d²u| + |A| |du|`, which bounds both Hessians. -/
def total (u : M → ℝ) (x : M) : ℝ :=
  second F u x + F.rotationSize hg x * covectorLength g (mvfderiv I u) x

/-- The corresponding quantity for the cut derivatives. -/
def cutTotal (χ u : M → ℝ) (x : M) : ℝ :=
  cutSecond F χ u x + F.rotationSize hg x * (|χ x| * covectorLength g (mvfderiv I u) x)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem total_limit (u : M → ℝ) (x : M) :
    ∀ᶠ m : ℕ in atTop, cutTotal F hg (cutoff z (m+1)) u x = total F hg u x := by
  filter_upwards [eventually_ge_atTop ⌈‖z x‖⌉₊] with m hm
  have hm' : ‖z x‖ ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hρ : (0:ℝ) < m+1 := by positivity
  have ho : IsOpen {y : M | ‖z y‖ < m+1} := isOpen_lt z.continuous.norm continuous_const
  have h₁ : ∀ᶠ y in 𝓝 x, cutoff z (m+1) y = 1 := by
    filter_upwards [ho.mem_nhds (show ‖z x‖ < m+1 by linarith)] with y hy
    exact cutoff_one z hρ (le_of_lt hy)
  have h₂ (j : Fin 3) : cutDerivative F (cutoff z (m+1)) u j =ᶠ[𝓝 x] along F j u :=
    h₁.mono fun y hy => by rw [cutDerivative,hy,one_mul]
  have h₃ (i j : Fin 3) :
      F.component (mvfderiv I (cutDerivative F (cutoff z (m+1)) u j)) i x =
        F.component (mvfderiv I (along F j u)) i x := along_congr F (h₂ j) i
  have h₄ : cutSecond F (cutoff z (m+1)) u x = second F u x := by
    simp only [cutSecond,second,Frame.secondSize,h₃]
  rw [cutTotal,total,h₄,h₁.self_of_nhds,abs_one,one_mul]

/-- A uniform bound of the cut quantities passes to the limit. -/
theorem total_norm (hu : ContMDiff I ℝ₀ ∞ u) {p C : ℝ≥0∞}
    (h : ∀ m : ℕ, eLpNorm (cutTotal F hg (cutoff z (m+1)) u) p (volumeMeasure hg) ≤ C) :
    eLpNorm (total F hg u) p (volumeMeasure hg) ≤ C := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun m : ℕ => cutTotal F hg (cutoff z (m+1)) u) (.of_forall h) (fun m => ?_)
    (.of_forall fun x =>
      tendsto_const_nhds.congr' ((total_limit z F hg u x).mono fun _ h => h.symm))
  exact ((cutSecond_continuous F hg hu (cutoff_smooth z _)).add
    ((rotationSize_continuous F hg).mul ((cutoff_smooth z _).continuous.abs.mul
      (length_continuous hg hu)))).aestronglyMeasurable

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem total_nonneg (u : M → ℝ) (x : M) : 0 ≤ total F hg u x :=
  add_nonneg (second_nonneg F u x)
    (mul_nonneg (F.rotationSize_nonneg hg x) (Frame.length_nonneg _ _))

/-- Both Hessians are bounded by the total quantity. -/
theorem hessians_le_total (hu : ContMDiff I ℝ₀ ∞ u) (p : ℝ≥0∞) :
    eLpNorm (second F u) p (volumeMeasure hg) ≤ eLpNorm (total F hg u) p (volumeMeasure hg) ∧
    eLpNorm (Green.LogLapse.P hg u) p (volumeMeasure hg) ≤
      eLpNorm (total F hg u) p (volumeMeasure hg) := by
  constructor
  · refine eLpNorm_mono fun x => ?_
    rw [Real.norm_of_nonneg (second_nonneg F u x),Real.norm_of_nonneg (total_nonneg F hg u x)]
    exact le_add_of_nonneg_right
      (mul_nonneg (F.rotationSize_nonneg hg x) (Frame.length_nonneg _ _))
  · refine eLpNorm_mono fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ Green.LogLapse.P hg u x from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (total_nonneg F hg u x)]
    exact hessian_le F hg hu x

end Limit

end Curvature.LeafHessian
