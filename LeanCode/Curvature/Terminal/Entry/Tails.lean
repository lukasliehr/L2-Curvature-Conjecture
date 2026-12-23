import Curvature.Restart.WeightedExterior.Pointwise
import Curvature.Strategy.CapSpaces.CollarGradient
import Curvature.Terminal.CoefficientWindow
import Curvature.Terminal.Comparability
import Curvature.Terminal.Entry.Flow
import Curvature.Weighted.Products.Pointwise

/-!
# Uniform tails, the lower bound of the lapse and the coefficient bounds

For Lemma `st:a20-reference-buffer:coefficients`. On a compact interval the lapse of a flow has a
positive lower bound, since it is continuous and tends to one uniformly. The second form has uniform
tails, and the evolution equation transfers the decay of the initial metric to every time. The
interpolation between `L²` and the supremum gives the `L³` tail of the metric gradient. With the
regularity of the lapse estimates these are the coefficient bounds on the whole interval.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius BoundedContinuousFunction
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal.Entry

open Coulomb.Window (BoundedPath SobolevPath)
open LowReference (CoefficientBounds boundedPath_orders sobolevPath_orders)
open Recovery.LapseStep (GlobalFlow)
open Sobolev (classicalGradient)
open Weighted (MemWeighted X)

/-- A continuous function in a weighted class with exponent at most zero has a tail limit. -/
theorem weighted_tail {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : X → V} {δ : ℝ} (hδ : δ ≤ 0) (hf : MemWeighted ⊤ 2 δ f)
    (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ x : X, R < ‖x‖ → ‖f x‖ ≤ ε := by
  obtain ⟨R,hR⟩ := ((hf.pointwise_decay hc).eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨R,fun x hx => ?_⟩
  have h₂ := (le_iSup₂ (f := fun x (_ : R ≤ ‖x‖) => ‖Weighted.powWeight (-δ) f x‖ₑ) x
    hx.le).trans_lt hR
  rw [← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff hε,Weighted.powWeight_norm] at h₂
  have h₃ : 1 ≤ Weighted.weight x ^ (-δ) :=
    Real.one_le_rpow (Weighted.weight_ge_one x) (by linarith)
  nlinarith [norm_nonneg (f x)]

section Flow

variable {a Λ : ℝ} {g k : ℝ → BilinearField 𝓘(ℝ,X) X} {n : ℝ → X → ℝ} (h : GlobalFlow a Λ g k n)

include h

/-- **The lapse has a positive lower bound on the compact interval.** -/
theorem lapse_lower (h₁ : ∀ t ∈ Icc 0 a, Tendsto (n t) (cocompact X) (𝓝 1)) :
    ∃ ν ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 a, ∀ x, n t x ∈ Icc ν 1 := by
  obtain ⟨F,hF,he⟩ := (h.jets 0 0).2.2.1
  rw [Connection.Buffer.Path,if_neg h.pos.ne] at hF
  let G : ℝ → X →ᵇ ℝ := fun t => Connection.Buffer.Cb.read (Connection.Buffer.zero 0) (F t) -
    BoundedContinuousFunction.const X 1
  obtain ⟨R,hR⟩ := uniform_tail isCompact_Icc (G := G) (f := fun t x => n t x - 1)
    (((Connection.Buffer.Cb.read (Connection.Buffer.zero 0)).continuous.comp_continuousOn
      hF.continuousOn).sub continuousOn_const)
    (fun t ht => funext fun x => congrArg (fun u : ℝ => u - 1) (congrFun (he t ht) x))
    (fun t ht => by simpa using (h₁ t ht).sub_const 1) (ε := 1/2) (by norm_num)
  have hc : ContinuousOn (fun z : ℝ × X => n z.1 z.2) (Icc 0 a ×ˢ closedBall 0 (max R 0)) :=
    ((LowReference.smooth_iff h.pos).mp h.smooth_lapse).continuousOn.mono
      (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨z,hz,hm⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:X) (max R 0))).exists_isMinOn
    ⟨((0:ℝ),(0:X)),⟨⟨le_rfl,h.pos.le⟩,mem_closedBall_self (le_max_right _ _)⟩⟩ hc
  have hp := h.range z.1 hz.1 z.2
  refine ⟨min (n z.1 z.2) (1/2),⟨lt_min hp.1 (by norm_num),(min_le_left _ _).trans hp.2⟩,
    fun t ht x => ⟨?_,(h.range t ht x).2⟩⟩
  by_cases hx : ‖x‖ ≤ max R 0
  · exact (min_le_left _ _).trans
      (hm (show (t,x) ∈ _ from ⟨ht,mem_closedBall_zero_iff.mpr hx⟩))
  · have h₂ := hR t ht x ((le_max_left _ _).trans_lt (not_le.mp hx))
    rw [Real.norm_eq_abs,abs_le] at h₂
    exact (min_le_right _ _).trans (by linarith [h₂.1])

/-- The decay of the initial metric is preserved uniformly, since the second form has uniform tails
and `∂ₜg = -2nk` with `0 < n ≤ 1`. -/
theorem metric_tail (h₀ : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : X, R < ‖x‖ →
      ‖components (g 0) x - 1‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t ∈ Icc 0 a, ∀ x : X, R < ‖x‖ → ‖components (g t) x - 1‖ ≤ ε := by
  have ha := h.pos
  obtain ⟨R₁,hR₁⟩ := sobolev_tail ha (h.jets 2 0).2.2.2.2.1
    (fun t ht => (h.slice_second ht).continuous) (ε := ε/(36*a)) (by positivity)
  obtain ⟨R₂,hR₂⟩ := h₀ (ε/2) (half_pos hε)
  refine ⟨max R₁ R₂,fun t ht x hx => ?_⟩
  have h₁ (i j : Fin 3) : ‖components (g t) x i j - components (g 0) x i j‖ ≤ ε/18 := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 a) :
        ‖-2 * n s x * components (k s) x i j‖ ≤ 2 * (ε/(36*a)) := by
      have h₂ := h.range s hs x
      have h₃ := (Restart.Exterior.entry_le (components (k s) x) i j).trans
        (hR₁ s hs x ((le_max_left _ _).trans_lt hx))
      rw [norm_mul,norm_mul,norm_neg,Real.norm_two,Real.norm_of_nonneg h₂.1.le,Real.norm_eq_abs]
      have h₄ : n s x * |components (k s) x i j| ≤ 1 * (ε/(36*a)) :=
        mul_le_mul h₂.2 h₃ (abs_nonneg _) zero_le_one
      linarith
    have h₄ := (convex_Icc 0 a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => h.rate_metric hs i j x) hd (left_mem_Icc.mpr ha.le) ht
    refine h₄.trans ?_
    rw [sub_zero,Real.norm_of_nonneg ht.1]
    refine (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num
  have h₂ : ‖components (g t) x - components (g 0) x‖ ≤ ε/2 := by
    refine (entry_sum _).trans ((Finset.sum_le_sum fun i _ => h₁ i.1 i.2).trans (le_of_eq ?_))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have h₃ := hR₂ x ((le_max_right _ _).trans_lt hx)
  linarith [norm_sub_le_norm_sub_add_norm_sub (components (g t) x) (components (g 0) x) 1]

/-- The uniform `L³` tail of the metric gradient, by interpolation between the uniform `L²` bound
and the uniform tail of the supremum. -/
theorem gradient_tail : Tendsto (fun R : ℝ => ⨆ t ∈ Icc 0 a,
    eLpNorm (classicalGradient (components (g t))) 3 (volume.restrict {z : X | R < ‖z‖}))
    atTop (𝓝 0) := by
  have ha := h.pos
  obtain ⟨C,hC,hb⟩ := (h.sobolev 0).1.lebesgue
  have hs (t : ℝ) (ht : t ∈ Icc 0 a) : Continuous (classicalGradient (components (g t))) :=
    (gradient_contDiff (h.slice_metric ht)).continuous
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hl : Tendsto (fun δ : ℝ => ENNReal.ofReal C ^ (2/3:ℝ) * ENNReal.ofReal δ ^ (1/3:ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun δ : ℝ => ENNReal.ofReal δ ^ (1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h₂ := (ENNReal.continuous_rpow_const (y := (1/3:ℝ))).tendsto 0 |>.comp
        ((ENNReal.continuous_ofReal.tendsto' (0:ℝ) 0 ENNReal.ofReal_zero).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0)))
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h₂
    have h₃ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C ^ (2/3:ℝ)) h₁
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    rwa [mul_zero] at h₃
  obtain ⟨δ,hδ,hδ₀⟩ := ((hl.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  obtain ⟨R,hR⟩ := sobolev_tail ha (h.jets 2 0).2.2.2.1 hs hδ₀
  filter_upwards [eventually_ge_atTop R] with r hr
  refine iSup₂_le fun t ht => ?_
  refine (Strategy.CapSpaces.three_le (hs t ht).norm.measurable).trans
    (le_trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num))) hδ.le)
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [← ofReal_lpNorm (hb t ht).1]
    exact ENNReal.ofReal_le_ofReal (hb t ht).2
  · refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with z hz
    exact hR t ht z (hr.trans_lt hz)

/-- **The coefficient bounds of a flow** with decaying initial metric and normalized lapse. -/
theorem flow_coefficients (h₀ : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : X, R < ‖x‖ →
      ‖components (g 0) x - 1‖ ≤ ε)
    (h₁ : ∀ t ∈ Icc 0 a, Tendsto (n t) (cocompact X) (𝓝 1)) :
    ∃ ν : ℝ, CoefficientBounds 0 a Λ ν g n k := by
  have ha := h.pos
  obtain ⟨ν,hν,hn⟩ := lapse_lower h h₁
  have hb (j : ℕ) : BoundedPath 0 a ⊤ j n :=
    (boundedPath_orders ha).mpr fun r => (h.jets j r).2.2.1
  refine ⟨ν,{
    one_le := h.one_le
    lower := hν
    comparable := h.comparable
    lapse := hn
    bounded_metric := fun j => (boundedPath_orders ha).mpr fun r => (h.jets j r).1
    bounded_inverse := fun j => (boundedPath_orders ha).mpr fun r => (h.jets j r).2.1
    bounded_lapse := hb
    bounded_reciprocal := fun j => (hb j).comp_compact (K := Icc ν 1) (U := Ioi 0)
      (P := fun y => y⁻¹) isCompact_Icc isOpen_Ioi (fun y hy => hν.1.trans_le hy.1)
      (fun y hy => (contDiffAt_inv ℝ (ne_of_gt hy)).contDiffWithinAt) hn
    metric_path := fun j => (sobolevPath_orders ha).mpr fun r => (h.jets j r).2.2.2.1
    lapse_path := fun j => (sobolevPath_orders ha).mpr fun r => (h.jets j r).2.2.2.2.2
    second_path := fun j => (sobolevPath_orders ha).mpr fun r => (h.jets j r).2.2.2.2.1
    tail := tail_iff.mpr ⟨?_,gradient_tail h⟩ }⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ,-,hδ₀,hδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨R,hR⟩ := metric_tail h h₀ (ENNReal.ofReal_pos.mp hδ₀)
  filter_upwards [eventually_ge_atTop R] with r hr
  refine iSup₂_le fun t ht => le_trans (eLpNormEssSup_le_of_ae_bound ?_) hδ.le
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with z hz
  exact hR t ht z (hr.trans_lt hz)

end Flow

end Curvature.Terminal.Entry
