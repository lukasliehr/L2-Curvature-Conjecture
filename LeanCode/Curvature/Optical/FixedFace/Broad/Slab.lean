import Curvature.Optical.FixedFace.Charts
import Curvature.Optical.RayChart.Result

/-!
# The slab inputs of the broad angular estimates

`st:fm114-1:broad-inputs`, items (i), (ii) and (iii). The record contains the provisional lapse data
at `S = s`, the derivative bounds of the coefficients, the seed with its bounds, the two signed
phases and their chart bounds. The normalized phases are null with velocity of `nV` at most `√Λ`,
and the ray theorem gives the charts of both branches from the tests on one branch.
-/

open Filter MeasureTheory Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.FixedFace

open Angular (Sphere Space)
open Dispersive (angularD)
open NormalData (ChartBounds Event Family Seed Sign)
open NormalizedPhase (Conclusions InitialTest Product RayTest SignedPhase scaled)
open Parabolic (spatialDeriv)

/-- The numbers of `metricRegularity` and `seedBounds`. They are fixed before the slab. -/
structure Numbers where
  (B₁ B₂ K₀ c₀ C₀ A₀ : ℝ)
  first_nonneg : 0 ≤ B₁
  second_nonneg : 0 ≤ B₂
  hessian_nonneg : 0 ≤ K₀
  initial_pos : 0 < c₀
  initial_ordered : c₀ ≤ C₀
  one_le : 1 ≤ A₀

/-- The numerical bounds for the ray theorem on `[0,s]`, with `m = min(1/2,Λ⁻¹)` and `M = Λ`. -/
def Numbers.bounds (N : Numbers) {s Λ : ℝ} (hs : 0 < s) (hΛ : 1 ≤ Λ) : NormalBounds where
  L := s
  m := min (1/2) Λ⁻¹
  M := Λ
  B₁ := N.B₁
  B₂ := N.B₂
  K₀ := N.K₀
  c₀ := N.c₀
  C₀ := N.C₀
  A₀ := N.A₀
  time_pos := hs
  lower_pos := lt_min (by norm_num) (inv_pos.mpr (zero_lt_one.trans_le hΛ))
  ordered := (min_le_left _ _).trans (by linarith only [hΛ])
  first_nonneg := N.first_nonneg
  second_nonneg := N.second_nonneg
  hessian_nonneg := N.hessian_nonneg
  initial_pos := N.initial_pos
  initial_ordered := N.initial_ordered
  one_le := N.one_le

/-- Items (i), (ii) and (iii) of `st:fm114-1:broad-inputs`. The field `slab` holds the normal
product with its comparison, the vacuum and maximal equations, the frame and the sizes of (iii). -/
structure SlabInputs (K Λ s h η : ℝ) where
  slab : Lapse.Data s Λ η
  lapseSmall : η ≤ Lapse.provisionalThreshold Λ
  small : h ∈ Icc (0:ℝ) (1/1000)
  numbers : Numbers
  metricRegularity : ∀ t ∈ Icc 0 s, ∀ x,
    max ‖spatialDeriv (product slab).n (t,x)‖ ‖spatialDeriv (product slab).g (t,x)‖ ≤ numbers.B₁ ∧
      max ‖spatialDeriv (spatialDeriv (product slab).n) (t,x)‖
        ‖spatialDeriv (spatialDeriv (product slab).g) (t,x)‖ ≤ numbers.B₂
  seed : Seed
  seed_smooth : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ seed
  seedBounds : (∀ w x, ‖Dx seed w x‖ ∈ Icc numbers.c₀ numbers.C₀) ∧
    (∀ w x, ‖Dxx seed w x‖ ≤ numbers.K₀) ∧ ChartBounds seed numbers.A₀
  u : Sign → Family
  signedPhases : ∀ σ, SignedPhase (product slab) seed σ (u σ)
  branch : Sign
  chartRaySize : RayTest (product slab) (scaled branch (u branch)) (Icc 0 s) h
  chartCapSize : InitialTest (product slab) (scaled branch (u branch)) h
  Kch : ℝ
  chart_one : 1 ≤ Kch
  chart_le : 9 * Kch ^ 6 ≤ K
  signedChartBounds : ∀ σ, ∀ p ∈ (product slab).slab, ∀ θ,
    (product slab).b (scaled σ (u σ)) p θ ∈ Icc Kch⁻¹ Kch ∧
      ‖angularD ((product slab).b (scaled σ (u σ)) p) θ‖ ≤ Kch ∧
        ∀ v, Kch⁻¹ * ‖v‖^2 ≤ (product slab).G (scaled σ (u σ)) p θ v v ∧
          (product slab).G (scaled σ (u σ)) p θ v v ≤ Kch * ‖v‖^2

namespace SlabInputs

variable {K Λ s h η : ℝ} (I : SlabInputs K Λ s h η)

/-- The normal product of the slab. -/
abbrev P : Product s Λ⁻¹ (Icc 0 s) := product I.slab

/-- The normalized phase `U = εu_ε`. -/
abbrev U (σ : Sign) : Family := scaled σ (I.u σ)

include I in
theorem nine_le : 9 ≤ K :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ I.chart_one)).trans I.chart_le

include I in
theorem one_le : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 9).trans I.nine_le

include I in
theorem two_le : 2 ≤ K := (by norm_num : (2:ℝ) ≤ 9).trans I.nine_le

/-- The coefficients and the seed as a datum of `st:fd031-1:normal-data` of length s. -/
def datum : NormalData (I.numbers.bounds I.slab.time.1 I.slab.one) where
  n := I.P.n
  g := I.P.g
  a := I.seed
  smooth_n := I.P.smooth_n
  smooth_g := I.P.smooth_g
  lapse t ht x := ⟨(min_le_left _ _).trans (I.slab.lapse (t,x) ⟨ht,mem_univ x⟩).1,
    (I.slab.lapse (t,x) ⟨ht,mem_univ x⟩).2.trans I.slab.one⟩
  symmetric := I.P.symmetric
  metric t ht x v := by
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (I.P.metric_lower t ht x v),?_⟩
    rw [← NormalizedPhase.form_apply]
    change NormalizedPhase.form (coefMatrix (I.slab.g (t,x))) v v ≤ _
    rw [form_coef]
    exact (I.slab.comparison (t,x) ⟨ht,mem_univ x⟩ v).2
  first t ht x := (I.metricRegularity t ht x).1
  second t ht x := (I.metricRegularity t ht x).2
  smooth_a := I.seed_smooth
  gradient := I.seedBounds.1
  hessian := I.seedBounds.2.1
  charts := I.seedBounds.2.2

/-- Each branch is a normalized phase, with `TU = -|∇U| < 0`. -/
theorem phase (σ : Sign) : NormalizedPhase.Phase I.P (I.U σ) := (I.signedPhases σ).normalized

/-- The ray theorem on `[0,s]` for the two signed phases. -/
theorem conclusions : Conclusions I.P I.seed h I.u :=
  NormalizedPhase.conclusions I.seed_smooth I.seedBounds.2.2 I.signedPhases
    ((inv_le_one_of_one_le₀ I.slab.one).trans I.slab.one)
      (fun t ht x v => (I.datum.metric t ht x v).2) I.small I.chartRaySize I.chartCapSize

/-- At a fixed angle `∇U = b⁻¹L` is null and `TU = -b⁻¹ < 0`. -/
theorem eikonal (σ : Sign) (θ : Sphere) {p : Event} (hp : p ∈ I.P.slab) :
    (∀ X, I.P.metric p ((I.P.b (I.U σ) p θ)⁻¹ • I.P.L (I.U σ) p θ) X = I.P.dU (I.U σ) p θ X) ∧
      I.P.metric p ((I.P.b (I.U σ) p θ)⁻¹ • I.P.L (I.U σ) p θ)
        ((I.P.b (I.U σ) p θ)⁻¹ • I.P.L (I.U σ) p θ) = 0 ∧
      I.P.TU (I.U σ) p θ = -I.P.length p (I.P.grad (I.U σ) p θ) ∧ I.P.TU (I.U σ) p θ < 0 := by
  have hb := ((I.phase σ).b_pos hp θ).ne'
  refine ⟨fun X => ?_,?_,(I.phase σ).equation p hp θ,(I.phase σ).negative p hp θ⟩
  · rw [map_smul,smul_apply,smul_eq_mul,(I.phase σ).L_pair hp θ,inv_mul_cancel_left₀ hb]
  · rw [map_smul,map_smul,smul_apply,(I.phase σ).L_null hp θ,smul_zero,smul_zero]

/-- The velocity `nV` has Euclidean length at most `√Λ`. -/
theorem velocity_bound (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 s) (x : Space) :
    ‖I.P.velocity (I.U σ) θ (t,x)‖ ≤ √Λ := by
  have hp : (t,x) ∈ I.P.slab := ⟨ht,mem_univ x⟩
  have hΛ := zero_lt_one.trans_le I.slab.one
  have hn := I.slab.lapse (t,x) hp
  have hV := (I.phase σ).V_unit hp θ
  have hv := I.P.metric_lower t ht x (I.P.velocity (I.U σ) θ (t,x))
  rw [← NormalizedPhase.form_apply] at hv
  have he : I.P.h (t,x) (I.P.velocity (I.U σ) θ (t,x)) (I.P.velocity (I.U σ) θ (t,x)) =
      I.slab.n (t,x) ^ 2 := by
    change I.P.h (t,x) (I.slab.n (t,x) • I.P.V (I.U σ) (t,x) θ)
      (I.slab.n (t,x) • I.P.V (I.U σ) (t,x) θ) = _
    rw [map_smul,map_smul,smul_apply,hV,smul_eq_mul,smul_eq_mul,mul_one,sq]
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ : Λ⁻¹ * ‖I.P.velocity (I.U σ) θ (t,x)‖ ^ 2 ≤ 1 := by
    refine (hv.trans_eq he).trans ?_
    nlinarith only [hn.1,hn.2]
  rwa [inv_mul_le_iff₀ hΛ,mul_one] at h₁

/-- The flow F of `nV` from the initial slice, and the velocity nL of the ray `(t,F_t(x))`. -/
theorem flow (σ : Sign) (θ : Sphere) : Slab.Smooth (Icc 0 s) (I.P.velocity (I.U σ) θ) ∧
    ∃ F G : Event → Space, PrefixFlow (Icc 0 s) (I.P.velocity (I.U σ) θ) F G ∧
      ∀ t ∈ Icc 0 s, ∀ x, HasDerivWithinAt (fun r => ((r,F (r,x)) : Event))
        (I.P.n (t,F (t,x)) • I.P.L (I.U σ) (t,F (t,x)) θ) (Icc 0 s) t := by
  have hs := (I.phase σ).smooth_velocity θ
  obtain ⟨F,G,hF⟩ := prefix_flow I.slab.time.1 (.inl rfl) hs (Real.sqrt_nonneg Λ)
    fun t ht x => I.velocity_bound σ θ ht x
  refine ⟨hs,F,G,hF,fun t ht x => ?_⟩
  rw [← NormalizedPhase.Phase.generator_velocity θ ⟨ht,mem_univ _⟩]
  exact (hasDerivWithinAt_id t _).prodMk (hF.solution x t ht)

/-- The hypotheses of `quantitative_charts` for the datum on the full interval `[0,s]`. The
increment of that theorem is chosen from the numbers alone. -/
theorem tests (hn : ∀ t ∈ Icc 0 s, ∀ x, I.datum.n (t,x) ∈ Icc (1/2:ℝ) 2) :
    let P := I.datum.product I.slab.time.2 I.slab.time.1 le_rfl (.inl rfl) hn
    (∀ σ, SignedPhase P I.datum.a σ (I.u σ)) ∧
      RayTest P (scaled I.branch (I.u I.branch)) (Icc 0 s) h ∧
        InitialTest P (scaled I.branch (I.u I.branch)) h := by
  intro P
  have hE : I.P.Extends P := ⟨Subset.rfl,fun _ _ => rfl,rfl,rfl⟩
  exact ⟨fun σ => ⟨(I.signedPhases σ).smooth,(I.signedPhases σ).nonzero,
    (I.signedPhases σ).equation,(I.signedPhases σ).initial⟩,
      I.chartRaySize.transfer hE (I.phase I.branch) (s := id) (fun _ _ _ => rfl) Subset.rfl
        measurableSet_Icc,I.chartCapSize.extend hE (left_mem_Icc.mpr I.slab.time.1.le)
          fun _ _ _ => rfl⟩

end SlabInputs

end Curvature.Optical.FixedFace
