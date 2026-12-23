import Curvature.ProductSlab.Impulse.CapInverse
import Curvature.ProductSlab.Impulse.MovingMap
import Curvature.Restart.Completed.Background.Density
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.Holder

/-!
# Integrating cut families in `L²`

Lemma `st:fd161-1:cut-integral`. Multiplication by a bounded measurable coefficient is a bounded
operator on `Lᵖ`. The cuts `1_{τ ≥ s}` depend strongly continuously on s if the levels of τ are null
sets, by dominated convergence. Hence `C_{b(γ)}Lf(γ)` is strongly measurable. The norm of its
integral in an equivalent norm is bounded with a norming functional of the integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Restart.Completed.Background (tendsto_eLpNorm_zero)

section Coefficient

variable {Y F 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : Y → 𝕜}

open Classical in
/-- Multiplication by a bounded measurable coefficient on `Lᵖ`, zero for other coefficients. -/
def coeffL (c : Y → 𝕜) : Lp F p μ →L[𝕜] Lp F p μ :=
  if h : MemLp c ⊤ μ then (ContinuousLinearMap.lsmul 𝕜 𝕜).holderL μ ⊤ p p h.toLp else 0

theorem coeffL_ae (h : MemLp c ⊤ μ) (g : Lp F p μ) : coeffL c g =ᵐ[μ] fun y => c y • g y := by
  rw [coeffL,dif_pos h]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p) (ContinuousLinearMap.lsmul 𝕜 𝕜)
    h.toLp g,h.coeFn_toLp] with y h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  rfl

theorem coeffL_norm (h : MemLp c ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᵐ y ∂μ, ‖c y‖ ≤ C) :
    ‖(coeffL c : Lp F p μ →L[𝕜] Lp F p μ)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun g => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeffL_ae h g,hc] with y h₁ h₂
  rw [h₁,norm_smul]
  gcongr

end Coefficient

section Mask

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The indicator `χ_s(t)` of `t ≥ s`. -/
def mask (s t : ℝ) : 𝕜 := if s ≤ t then 1 else 0

variable {𝕜}

theorem mask_of_le {s t : ℝ} (h : s ≤ t) : mask 𝕜 s t = 1 := if_pos h

theorem mask_of_lt {s t : ℝ} (h : t < s) : mask 𝕜 s t = 0 := if_neg h.not_ge

theorem mask_norm (s t : ℝ) : ‖mask 𝕜 s t‖ ≤ 1 := by
  unfold mask
  split_ifs <;> simp

theorem mask_joint : Measurable fun z : ℝ × ℝ => mask 𝕜 z.1 z.2 :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
    measurable_const

/-- Off the diagonal the indicator is locally constant in s. -/
theorem mask_birth {s t : ℝ} (h : t ≠ s) : ∀ᶠ r in 𝓝 s, mask 𝕜 r t = mask 𝕜 s t := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [lt_mem_nhds h] with r hr
    rw [mask_of_lt hr,mask_of_lt h]
  · filter_upwards [gt_mem_nhds h] with r hr
    rw [mask_of_le hr.le,mask_of_le h.le]

/-- Off the diagonal the indicator is locally constant in t. -/
theorem mask_time {s t : ℝ} (h : t ≠ s) : ∀ᶠ r in 𝓝 t, mask 𝕜 s r = mask 𝕜 s t := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [gt_mem_nhds h] with r hr
    rw [mask_of_lt hr,mask_of_lt h]
  · filter_upwards [lt_mem_nhds h] with r hr
    rw [mask_of_le hr.le,mask_of_le h.le]

variable {Y F : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {τ : Y → ℝ}

theorem mask_mem (hτ : Measurable τ) (s : ℝ) : MemLp (fun y => mask 𝕜 s (τ y)) ⊤ μ :=
  memLp_top_of_bound (mask_joint.comp (measurable_const.prodMk hτ)).aestronglyMeasurable 1
    (.of_forall fun _ => mask_norm _ _)

variable (𝕜) in
/-- The cut `C_sg = 1_{τ ≥ s} g` on `Lᵖ`. -/
def masked (τ : Y → ℝ) (s : ℝ) : Lp F p μ →L[𝕜] Lp F p μ := coeffL fun y => mask 𝕜 s (τ y)

theorem masked_ae (hτ : Measurable τ) (s : ℝ) (g : Lp F p μ) :
    masked 𝕜 τ s g =ᵐ[μ] fun y => mask 𝕜 s (τ y) • g y := coeffL_ae (mask_mem hτ s) g

theorem masked_norm (hτ : Measurable τ) (s : ℝ) :
    ‖(masked 𝕜 τ s : Lp F p μ →L[𝕜] Lp F p μ)‖ ≤ 1 :=
  coeffL_norm (mask_mem hτ s) zero_le_one (.of_forall fun _ => mask_norm _ _)

theorem masked_le (hτ : Measurable τ) (s : ℝ) (g : Lp F p μ) : ‖masked 𝕜 τ s g‖ ≤ ‖g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [masked_ae (𝕜 := 𝕜) hτ s g] with y hy
  rw [hy,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_norm _ _)

/-- The cuts are strongly continuous in the birth time if all levels of τ are null sets. -/
theorem masked_continuous (hp : p ≠ ⊤) (hτ : Measurable τ) (hn : ∀ t, μ (τ ⁻¹' {t}) = 0)
    (g : Lp F p μ) : Continuous fun s => masked 𝕜 τ s g := by
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_
  have hm (s : ℝ) : Measurable fun y => mask 𝕜 s (τ y) :=
    mask_joint.comp (measurable_const.prodMk hτ)
  have h : Tendsto (fun s => eLpNorm (fun y => (mask 𝕜 s (τ y) - mask 𝕜 s₀ (τ y)) • g y) p μ)
      (𝓝 s₀) (𝓝 0) := by
    refine tendsto_eLpNorm_zero (zero_lt_one.trans_le Fact.out).ne' hp
      ((Lp.memLp g).norm.const_mul 2) (.of_forall fun s =>
        ((hm s).sub (hm s₀)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
      (.of_forall fun s => .of_forall fun y => ?_) ?_
    · rw [norm_smul]
      gcongr
      have h₁ := mask_norm (𝕜 := 𝕜) s (τ y)
      have h₂ := mask_norm (𝕜 := 𝕜) s₀ (τ y)
      exact (norm_sub_le _ _).trans (by linarith)
    · have h₀ : ∀ᵐ y ∂μ, τ y ≠ s₀ := measure_eq_zero_iff_ae_notMem.mp (hn s₀)
      filter_upwards [h₀] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mask_birth (𝕜 := 𝕜) hy] with s hs
      rw [hs,sub_self,zero_smul]
  refine h.congr fun s => eLpNorm_congr_ae ?_
  filter_upwards [masked_ae (𝕜 := 𝕜) hτ s g,masked_ae (𝕜 := 𝕜) hτ s₀ g] with y h₁ h₂
  rw [Pi.sub_apply,h₁,h₂,sub_smul]

end Mask

section Integral

variable {G Γ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [MeasurableSpace Γ] {ν : Measure Γ} {u : Γ → G} {C : ℝ}

/-- The triangle inequality for a Bochner integral in a continuous seminorm. -/
theorem seminorm_integral_le (p : Seminorm ℝ G) (hp : ∀ y, p y ≤ C * ‖y‖) (hu : Integrable u ν) :
    Integrable (fun γ => p (u γ)) ν ∧ p (∫ γ, u γ ∂ν) ≤ ∫ γ, p (u γ) ∂ν := by
  have hl : LipschitzWith C.toNNReal p := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,dist_eq_norm]
    exact (abs_sub_map_le_sub p x y).trans ((hp _).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)))
  have hi : Integrable (fun γ => p (u γ)) ν := by
    refine (hu.norm.const_mul C).mono' (hl.continuous.comp_aestronglyMeasurable hu.1)
      (.of_forall fun γ => ?_)
    rw [Real.norm_of_nonneg (apply_nonneg p _)]
    exact hp _
  refine ⟨hi,?_⟩
  by_cases hy : (∫ γ, u γ ∂ν) = 0
  · rw [hy,map_zero]
    exact integral_nonneg fun γ => apply_nonneg p _
  obtain ⟨g,hg,hle⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton (∫ γ, u γ ∂ν) (p (∫ γ, u γ ∂ν)) hy) p
    (fun c hc x => by rw [map_smul_eq_mul,Real.norm_of_nonneg hc.le]) (map_add_le_add p) (by
      rintro ⟨x,hx⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      refine (LinearPMap.mkSpanSingleton'_apply _ _ _ c hx).le.trans ?_
      change c • _ ≤ p (c • _)
      rw [map_smul_eq_mul,smul_eq_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg p _))
  let T : G →L[ℝ] ℝ := g.mkContinuous C fun x => by
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_,(hle x).trans (hp x)⟩
    have h := (hle (-x)).trans (hp (-x))
    rw [map_neg,norm_neg] at h
    linarith
  have hT : T (∫ γ, u γ ∂ν) = p (∫ γ, u γ ∂ν) := by
    exact (hg ⟨_,Submodule.mem_span_singleton_self (∫ γ, u γ ∂ν)⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  rw [← hT,← T.integral_comp_comm hu]
  exact integral_mono (T.integrable_comp hu) hi fun γ => hle _

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]

/-- The same for a seminorm over the scalar field of the space. -/
theorem seminorm_integral_le' (p : Seminorm 𝕜 G) (hp : ∀ y, p y ≤ C * ‖y‖) (hu : Integrable u ν) :
    Integrable (fun γ => p (u γ)) ν ∧ p (∫ γ, u γ ∂ν) ≤ ∫ γ, p (u γ) ∂ν :=
  seminorm_integral_le (p.restrictScalars ℝ) hp hu

end Integral

variable {Y Γ B₀ X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Y] [MeasurableSpace Γ] {μ : Measure Y}
    {ν : Measure Γ} [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedSpace 𝕜 B₀]
    [IsScalarTower ℝ 𝕜 B₀] [CompleteSpace B₀] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Lemma `st:fd161-1:cut-integral`. The function τ has null levels, `|·|` is a norm on `L²(Y;B₀)`
equivalent to the Bochner norm in which all cuts with births in I are contractive, and
`|Lx| ≤ K‖x‖`. If the births `b(γ)` lie in I, the family `C_{b(γ)}Lf(γ)` is Bochner integrable and
its integral has norm at most `K∫‖f‖dν`. In the lemma `I = [0,S]` and τ, b take values in I. -/
theorem cut_integral {I : Set ℝ} {τ : Y → ℝ} (hτ : Measurable τ) (hn : ∀ t, μ (τ ⁻¹' {t}) = 0)
    (p : Seminorm 𝕜 (Lp B₀ 2 μ)) {M : ℝ} (hp : CapNorm p M)
    (hc : ∀ s ∈ I, ∀ g, p (masked 𝕜 τ s g) ≤ p g) (L : X →L[𝕜] Lp B₀ 2 μ) {K : ℝ}
    (hK : ∀ x, p (L x) ≤ K * ‖x‖) {b : Γ → ℝ} (hb : Measurable b) (hI : ∀ᵐ γ ∂ν, b γ ∈ I)
    {f : Γ → X} (hf : Integrable f ν) :
    Integrable (fun γ => masked 𝕜 τ (b γ) (L (f γ))) ν ∧
      p (∫ γ, masked 𝕜 τ (b γ) (L (f γ)) ∂ν) ≤ K * ∫ γ, ‖f γ‖ ∂ν := by
  have hm : AEStronglyMeasurable (fun γ => masked 𝕜 τ (b γ) (L (f γ))) ν :=
    moving_map_ae (L := fun s => (masked 𝕜 τ s).comp L)
      (fun x => masked_continuous (by norm_num) hτ hn (L x)) hb hf.1
  have hi : Integrable (fun γ => masked 𝕜 τ (b γ) (L (f γ))) ν := by
    refine (hf.norm.const_mul ‖L‖).mono' hm (.of_forall fun γ => ?_)
    exact (masked_le hτ (b γ) (L (f γ))).trans (L.le_opNorm (f γ))
  have hle (y : Lp B₀ 2 μ) : p y ≤ M * ‖y‖ := (hp y).2
  have h := seminorm_integral_le' (𝕜 := 𝕜) (G := Lp B₀ 2 μ) (C := M) p hle hi
  refine ⟨hi,h.2.trans ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae h.1 (hf.norm.const_mul K) ?_
  filter_upwards [hI] with γ hγ
  exact (hc _ hγ _).trans (hK _)

end Curvature.ProductSlab.Impulse
