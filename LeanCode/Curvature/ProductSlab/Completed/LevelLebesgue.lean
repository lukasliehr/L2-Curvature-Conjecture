import Curvature.ProductSlab.Completed.LevelParts
import Curvature.ProductSlab.Completed.LevelVolume
import Curvature.ProductSlab.Completed.StripFrame
import Curvature.ProductSlab.Completed.VolumeLimit

/-!
# Level measures and Lebesgue measure on the strip

For `st:fd160-1:face-limit`. With `κ = n(det g)^{1/2}|dw|` the measures `κ⁻¹dν_s` disintegrate
the Lebesgue measure of the strip over the levels `w = s`. Since the integrals over the levels are
continuous in s, partial integration in `ℝ × ℝ³` gives the trace estimate
`|∫ F (det g)^{-1/2} dν_s| ≤ ∫ |∂_tF| dt dx` and the divergence theorem for fields tangent to the
levels on every level.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Wave (Point dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Cut

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set X} {χ : X → ℝ} {f g : X → E} {n : ℕ∞ω}

omit [NormedSpace ℝ X] in
theorem cut_continuous (hU : IsOpen U) (hχ : ContinuousOn χ U) (hg : Continuous g)
    (hs : tsupport g ⊆ U) : Continuous fun x => χ x • g x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact (hχ.continuousAt (hU.mem_nhds hx)).smul hg.continuousAt
  have he : (fun x => χ x • g x) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)] with y hy
    rw [hy,Pi.zero_apply,smul_zero]
  exact continuousAt_const.congr he.symm

theorem cut_contDiff (hU : IsOpen U) (hχ : ContDiff ℝ n χ) (hs : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ n f U) : ContDiff ℝ n fun x => χ x • f x := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)] with y hy
  rw [hy,Pi.zero_apply,zero_smul]

omit [NormedSpace ℝ X] in
theorem cut_compact (hg : HasCompactSupport g) : HasCompactSupport fun x => χ x • g x :=
  HasCompactSupport.intro hg.isCompact fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem tsupport_le {K : Set X} (hK : IsClosed K) (h : ∀ x ∉ K, g x = 0) : tsupport g ⊆ K :=
  closure_minimal (Function.support_subset_iff'.mpr h) hK

end Cut

variable {S : ℝ} {D : Data S} {W : Window S}

theorem incl_closed : Topology.IsClosedEmbedding (incl : W.J × Space → ℝ × Space) :=
  ⟨incl_embedding,by
    rw [show range (incl : W.J × Space → ℝ × Space) = Icc W.a W.b ×ˢ univ from
      Set.ext fun z => ⟨fun ⟨q,h⟩ => h ▸ ⟨q.1.2,mem_univ _⟩,fun h => ⟨(⟨z.1,h.1⟩,z.2),rfl⟩⟩]
    exact isClosed_Icc.prod isClosed_univ⟩

namespace Face

variable (H : Face D W)

/-- The function w of the face on the closed strip. -/
def phaseAt : ℝ × Space → ℝ := ext (D.w W H.σ H.θ)

theorem phaseAt_incl (q : W.J × Space) : H.phaseAt (incl q) = D.w W H.σ H.θ q := ext_incl _ _

theorem phaseAt_smooth : ContDiffOn ℝ ∞ H.phaseAt (Wave.Normal.strip W.a W.b) :=
  strip_smooth W (D.w_smooth H.σ H.θ W) (ext_incl _)

/-- The factor `κ = n(det g)^{1/2}|dw|` of the level measures. -/
def factor (q : W.J × Space) : ℝ := D.n W q * D.density W q * (H.null.b q)⁻¹

theorem b_continuous : Continuous H.null.b :=
  (Coarea.scalar_contMDiff H.null.smooth_b).continuous

theorem factor_pos (q : W.J × Space) : 0 < H.factor q :=
  mul_pos (mul_pos (D.n_pos W q) (D.density_pos W q)) (inv_pos.mpr (H.null.b_pos q))

theorem factor_continuous : Continuous H.factor :=
  ((D.n_continuous W).mul (D.density_continuous W)).mul
    (H.b_continuous.inv₀ fun q => (H.null.b_pos q).ne')

/-- `Tw = |dw|`. -/
theorem phase_normal (q : W.J × Space) :
    (D.setting W).T (D.w W H.σ H.θ) q = (H.null.b q)⁻¹ := by
  refine Eq.trans ?_ (H.optical q)
  change mvfderiv A _ q ((D.setting W).e 0 q) =
    mvfderiv A _ q (normal A (D.metric W) (cutClock W.J) q)
  rw [(D.setting W).e_zero]

/-- `e_kw = -N_k|dw|`. -/
theorem phase_spatial (q : W.J × Space) (k : Fin 3) :
    (D.setting W).d (D.w W H.σ H.θ) q k = -(H.normalComp k q * (H.null.b q)⁻¹) := by
  have h₂ := slice_gradient_dot q D (D.w W H.σ H.θ) ((D.setting W).e k.succ q)
    (by rw [(D.setting W).gram,if_neg (Fin.succ_ne_zero k).symm])
  have h₁ : H.normalComp k q = -H.null.b q * (D.setting W).d (D.w W H.σ H.θ) q k := by
    change D.metric W q (-H.null.b q • Coarea.sliceGradient A (D.metric W) (cutClock W.J)
      (D.w W H.σ H.θ) q) _ = _
    rw [map_smul,smul_apply,h₂]
    rfl
  have hb := (H.null.b_pos q).ne'
  rw [h₁]
  field_simp

theorem phase_timeD (q : W.J × Space) :
    timeD W.a W.b H.phaseAt (incl q) = D.n W q * (H.null.b q)⁻¹ := by
  have h := D.T_incl W H.phaseAt_smooth q.1 q.2
  have he : H.phaseAt ∘ incl = D.w W H.σ H.θ := funext H.phaseAt_incl
  have hn : D.lapseAt (q.1,q.2) = D.n W q := D.lapseAt_eq W q
  rw [he,hn] at h
  rw [← H.phase_normal,h,mul_inv_cancel_left₀ (D.n_pos W q).ne']
  rfl

theorem phase_frameD (q : W.J × Space) (k : Fin 3) :
    D.frameD k H.phaseAt (incl q) = -(H.normalComp k q * (H.null.b q)⁻¹) := by
  rw [← D.d_incl H.phaseAt_smooth,← H.phase_spatial]
  exact congrArg (fun f => (D.setting W).d f q k) (funext H.phaseAt_incl)

/-- The measures `n dt dA_t` of the levels of the phase of the face. -/
abbrev levels (s : ℝ) : Measure (W.J × Space) := D.level W H.σ H.θ s

theorem levels_integral {F : W.J × Space → ℂ} (hF : Continuous F) (s : ℝ) :
    ∫ q, F q ∂H.levels s = ∫ q : Coarea.Sheet (D.w W H.σ H.θ) s, F q.val ∂H.null.nuL s :=
  integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable

variable {G : ℝ × Space → ℂ}

theorem incl_compact (hk : HasCompactSupport G) :
    HasCompactSupport fun q : W.J × Space => G (incl q) := hk.comp_isClosedEmbedding incl_closed

/-- `dt dx = ds κ⁻¹dν_s`. -/
theorem levels_lebesgue (hG : Continuous G) (hk : HasCompactSupport G)
    (ht : tsupport G ⊆ openStrip W.a W.b) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ s, φ s • ∫ q, (H.factor q)⁻¹ • G (incl q) ∂H.levels s =
      ∫ z, φ (H.phaseAt z) • G z := by
  let w := D.w W H.σ H.θ
  let ρ (q : W.J × Space) := D.n W q * D.density W q
  have hρ (q) : 0 < ρ q := mul_pos (D.n_pos W q) (D.density_pos W q)
  have hρc : Continuous ρ := (D.n_continuous W).mul (D.density_continuous W)
  have hw : Continuous w := D.w_continuous H.σ H.θ W
  have hGi : Continuous fun q : W.J × Space => G (incl q) := hG.comp incl_continuous
  have hki : HasCompactSupport fun q : W.J × Space => G (incl q) := incl_compact hk
  let F (q : W.J × Space) := (φ (w q) * (ρ q)⁻¹) • G (incl q)
  have hF : Continuous F :=
    ((hφ.comp hw).mul (hρc.inv₀ fun q => (hρ q).ne')).smul hGi
  have hm : Measurable fun q => ENNReal.ofReal (ρ q) := hρc.measurable.ennreal_ofReal
  have he (q) : (ENNReal.ofReal (ρ q)).toReal • F q = φ (w q) • G (incl q) := by
    rw [ENNReal.toReal_ofReal (hρ q).le,smul_smul,mul_left_comm,mul_inv_cancel₀ (hρ q).ne',mul_one]
  have hi₀ : Integrable (fun q : W.J × Space => φ (w q) • G (incl q)) (W.dt.prod volume) :=
    ((hφ.comp hw).smul hGi).integrable_of_hasCompactSupport (HasCompactSupport.intro
      hki.isCompact fun q hq => (congrArg (φ (w q) • ·)
        (image_eq_zero_of_notMem_tsupport hq)).trans (smul_zero _))
  have hv : D.vol W = (W.dt.prod volume).withDensity fun q => ENNReal.ofReal (ρ q) := D.vol_eq W
  have hi : Integrable F (D.vol W) := by
    rw [hv,integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [he] using hi₀
  have h₁ : ∫ q, F q ∂D.vol W = ∫ s, ∫ q : Coarea.Sheet w s,
      H.null.b q.val • F q.val ∂H.null.nuL s :=
    ((D.vol_disintegration W H.σ H.θ).complex hF.measurable hi).2.2.2.2.2
  have h₂ : ∫ q, F q ∂D.vol W = ∫ z, φ (H.phaseAt z) • G z := by
    have hs : ∫ z, φ (H.phaseAt z) • G z =
        ∫ z in Wave.Normal.strip W.a W.b, φ (H.phaseAt z) • G z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (openStrip_subset (ht h)),
          smul_zero]).symm
    have hm' : (volume : Measure (ℝ × Space)).restrict (Wave.Normal.strip W.a W.b) =
        (stripTime W.a W.b).prod volume := by rw [strip_measure,Measure.restrict_univ]
    rw [hs,hm',← (incl_preserving W).integral_comp (incl_measurable W),hv,
      integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun q => ?_)
    beta_reduce
    rw [he,H.phaseAt_incl]
  rw [← h₂,h₁]
  congr 1
  funext s
  rw [H.levels_integral (F := fun q => (H.factor q)⁻¹ • G (incl q))
    ((H.factor_continuous.inv₀ fun q => (H.factor_pos q).ne').smul hGi),← integral_smul]
  congr 1
  funext q
  have hb := (H.null.b_pos q.val).ne'
  have hq : w q.val = s := q.property
  rw [smul_smul,smul_smul,hq]
  congr 1
  have : ρ q.val ≠ 0 := (hρ _).ne'
  change _ = H.null.b q.val * (φ s * (ρ q.val)⁻¹)
  rw [show H.factor q.val = ρ q.val * (H.null.b q.val)⁻¹ from rfl]
  field_simp

theorem levels_continuous (hG : Continuous G) (hk : HasCompactSupport G)
    (ht : tsupport G ⊆ openStrip W.a W.b) :
    Continuous fun s => ∫ q, (H.factor q)⁻¹ • G (incl q) ∂H.levels s := by
  have hF : Continuous fun q : W.J × Space => (H.factor q)⁻¹ • G (incl q) :=
    (H.factor_continuous.inv₀ fun q => (H.factor_pos q).ne').smul (hG.comp incl_continuous)
  have hz {q : W.J × Space} (hq : incl q ∉ tsupport G) : (H.factor q)⁻¹ • G (incl q) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hq,smul_zero]
  have hc : HasCompactSupport fun q : W.J × Space => (H.factor q)⁻¹ • G (incl q) :=
    HasCompactSupport.intro (incl_compact hk).isCompact fun q hq => (congrArg
      ((H.factor q)⁻¹ • ·) (image_eq_zero_of_notMem_tsupport hq)).trans (smul_zero _)
  simp only [H.levels_integral hF]
  refine H.null.nuL_integral_continuous hF hc fun q hq => ?_
  have h₁ : incl q ∈ tsupport G := closure_minimal (Function.support_subset_iff'.mpr fun q => hz)
    ((isClosed_tsupport G).preimage incl_continuous) hq
  change q.1.val ∈ interior (Icc W.a W.b)
  rw [interior_Icc]
  exact (ht h₁).1

/-- The derivative of a function which is smooth in the open strip. -/
theorem open_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    (hf : ContDiffOn ℝ 1 f (openStrip W.a W.b)) (v : ℝ × Space) :
    ContinuousOn (fun z => fderiv ℝ f z v) (openStrip W.a W.b) :=
  (hf.continuousOn_fderiv_of_isOpen (openStrip W.a W.b).isOpen le_rfl).clm_apply continuousOn_const

theorem open_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Space → E} (hf : ContDiffOn ℝ 1 f (openStrip W.a W.b)) {z : ℝ × Space}
    (hz : z ∈ openStrip W.a W.b) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((openStrip W.a W.b).isOpen.mem_nhds hz)).differentiableAt one_ne_zero

theorem phase_open : ContDiffOn ℝ 1 H.phaseAt (openStrip W.a W.b) :=
  (H.phaseAt_smooth.of_le (by simp)).mono openStrip_subset

/-- Partial integration against a function of the phase. -/
theorem phase_parts {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hG : ContDiff ℝ 1 G)
    (hk : HasCompactSupport G) (ht : tsupport G ⊆ openStrip W.a W.b) (v : ℝ × Space) :
    ∫ z, φ (H.phaseAt z) • fderiv ℝ G z v =
      -∫ z, (deriv φ (H.phaseAt z) * fderiv ℝ H.phaseAt z v) • G z := by
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have ho := (openStrip W.a W.b).isOpen
  have hw := H.phase_open
  have hd {z : ℝ × Space} (hz : z ∈ openStrip W.a W.b) :
      HasFDerivAt (fun z => φ (H.phaseAt z))
        (deriv φ (H.phaseAt z) • fderiv ℝ H.phaseAt z) z :=
    ((hφ₁.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt z
      (open_differentiable hw hz).hasFDerivAt
  have hG' : Continuous fun z => fderiv ℝ G z v :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht' : tsupport (fun z => fderiv ℝ G z v) ⊆ openStrip W.a W.b :=
    (tsupport_fderiv_apply_subset ℝ v).trans ht
  have hk' : HasCompactSupport fun z => fderiv ℝ G z v := hk.fderiv_apply (𝕜 := ℝ) v
  have hc₀ : ContinuousOn (fun z => φ (H.phaseAt z)) (openStrip W.a W.b) :=
    hφ.continuous.comp_continuousOn hw.continuousOn
  have hc₁ : ContinuousOn (fun z => deriv φ (H.phaseAt z) * fderiv ℝ H.phaseAt z v)
      (openStrip W.a W.b) := ((hφ.continuous_deriv (by simp)).comp_continuousOn
    hw.continuousOn).mul (open_deriv hw v)
  have he (z : ℝ × Space) : (deriv φ (H.phaseAt z) * fderiv ℝ H.phaseAt z v) • G z =
      fderiv ℝ (fun z => φ (H.phaseAt z)) z v • G z := by
    by_cases hz : z ∈ openStrip W.a W.b
    · rw [(hd hz).fderiv]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (ht h),smul_zero,smul_zero]
  simp only [he]
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_ ?_
    (fun z hz => (hd (ht hz)).differentiableAt) fun z _ => (hG.differentiable one_ne_zero) z
  · simp only [← he]
    exact (cut_continuous ho hc₁ hG.continuous ht).integrable_of_hasCompactSupport (cut_compact hk)
  · exact (cut_continuous ho hc₀ hG' ht').integrable_of_hasCompactSupport (cut_compact hk')
  · exact (cut_continuous ho hc₀ hG.continuous ht).integrable_of_hasCompactSupport (cut_compact hk)

theorem open_timeD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    {z : ℝ × Space} (hz : z ∈ openStrip W.a W.b) (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z (direction (d := 3) 0) = timeD W.a W.b f z :=
  (interior_timeD open_strip hz hf).symm

/-- The trace estimate on every level, with a constant independent of the phase. -/
theorem levels_trace (hG : ContDiff ℝ 1 G) (hk : HasCompactSupport G)
    (ht : tsupport G ⊆ openStrip W.a W.b) (s : ℝ) :
    ‖∫ q, (D.density W q)⁻¹ • G (incl q) ∂H.levels s‖ ≤
      ∫ z, ‖fderiv ℝ G z (direction (d := 3) 0)‖ := by
  let F (z : ℝ × Space) := fderiv ℝ H.phaseAt z (direction (d := 3) 0) • G z
  have ho := (openStrip W.a W.b).isOpen
  have hF : Continuous F := cut_continuous ho (open_deriv H.phase_open _) hG.continuous ht
  have hFk : HasCompactSupport F := cut_compact hk
  have hz {z : ℝ × Space} (hz : z ∉ tsupport G) : F z = 0 := by
    change _ • G z = 0
    rw [image_eq_zero_of_notMem_tsupport hz,smul_zero]
  have hFt : tsupport F ⊆ openStrip W.a W.b :=
    (tsupport_le (isClosed_tsupport G) fun z => hz).trans ht
  have he : ∫ q, (D.density W q)⁻¹ • G (incl q) ∂H.levels s =
      ∫ q, (H.factor q)⁻¹ • F (incl q) ∂H.levels s := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    beta_reduce
    by_cases hq : incl q ∈ openStrip W.a W.b
    · change _ = (H.factor q)⁻¹ • fderiv ℝ H.phaseAt (incl q) (direction (d := 3) 0) • G (incl q)
      rw [open_timeD hq (open_differentiable H.phase_open hq),H.phase_timeD,smul_smul]
      congr 1
      have h₁ := (D.n_pos W q).ne'
      have h₂ := (D.density_pos W q).ne'
      have h₃ := (H.null.b_pos q).ne'
      rw [factor]
      field_simp
    · rw [image_eq_zero_of_notMem_tsupport fun h => hq (ht h),
        hz fun h => hq (ht h),smul_zero,smul_zero]
  rw [he]
  refine Coarea.step_bound (H.levels_continuous hF hFk hFt) (fun φ hφ hb _ => ?_) s
  rw [H.levels_lebesgue hF hFk hFt (hφ.continuous_deriv (by simp))]
  have h₁ := H.phase_parts hφ hG hk ht (direction (d := 3) 0)
  simp only [F,smul_smul]
  rw [← neg_neg (∫ z, _),← h₁,norm_neg]
  have hi : Integrable fun z => fderiv ℝ G z (direction (d := 3) 0) :=
    ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hk.fderiv_apply (𝕜 := ℝ) _)
  refine norm_integral_le_of_norm_le hi.norm (.of_forall fun z => ?_)
  rw [norm_smul,Real.norm_of_nonneg (hb _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _).2

/-- The divergence theorem on every level for fields tangent to the levels, where the field V is
`κY` in the coordinates. -/
theorem levels_parts {V : Fin 4 → ℝ × Space → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hk : ∀ i, HasCompactSupport (V i)) (ht : ∀ i, tsupport (V i) ⊆ openStrip W.a W.b)
    (hw : ∀ z ∈ openStrip W.a W.b,
      ∑ i, V i z * fderiv ℝ H.phaseAt z (direction (d := 3) i) = 0)
    {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ 1 f (openStrip W.a W.b)) (s : ℝ) :
    ∫ q, (H.factor q)⁻¹ • ∑ i, fderiv ℝ (fun z => V i z • f z) (incl q)
      (direction (d := 3) i) ∂H.levels s = 0 := by
  let F (i : Fin 4) (z : ℝ × Space) := V i z • f z
  have ho := (openStrip W.a W.b).isOpen
  have hF (i) : ContDiff ℝ 1 (F i) := cut_contDiff ho (hV i) (ht i) hf
  have hz (i) {z : ℝ × Space} (hz : z ∉ tsupport (V i)) : F i z = 0 := by
    change V i z • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  have hFk (i) : HasCompactSupport (F i) := HasCompactSupport.intro (hk i).isCompact fun z => hz i
  have hFt (i) : tsupport (F i) ⊆ openStrip W.a W.b :=
    (tsupport_le (isClosed_tsupport (V i)) fun z => hz i).trans (ht i)
  let P (i : Fin 4) (z : ℝ × Space) := fderiv ℝ (F i) z (direction (d := 3) i)
  have hP (i) : Continuous (P i) :=
    ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hPk (i) : HasCompactSupport (P i) := (hFk i).fderiv_apply (𝕜 := ℝ) _
  have hPt (i) : tsupport (P i) ⊆ openStrip W.a W.b :=
    (tsupport_fderiv_apply_subset ℝ _).trans (hFt i)
  let G (z : ℝ × Space) := ∑ i, P i z
  have hG : Continuous G := continuous_finsetSum _ fun i _ => hP i
  have hG₀ {z : ℝ × Space} (h : z ∉ ⋃ i, tsupport (P i)) : G z = 0 :=
    Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)
  have hGk : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_iUnion fun i => (hPk i).isCompact) fun z => hG₀
  have hGt : tsupport G ⊆ openStrip W.a W.b := (tsupport_le
    (isClosed_iUnion_of_finite fun i => isClosed_tsupport (P i)) fun z => hG₀).trans
      (iUnion_subset hPt)
  have hc := H.levels_continuous hG hGk hGt
  have h₀ : (fun s => ∫ q, (H.factor q)⁻¹ • G (incl q) ∂H.levels s) =ᵐ[volume] fun _ => 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun φ hφ _ => ?_
    rw [H.levels_lebesgue hG hGk hGt hφ.continuous]
    have hi (i) : Integrable fun z => φ (H.phaseAt z) • P i z :=
      (cut_continuous ho (hφ.continuous.comp_continuousOn H.phase_open.continuousOn) (hP i)
        (hPt i)).integrable_of_hasCompactSupport (cut_compact (hPk i))
    have hi' (i) : Integrable fun z =>
        (deriv φ (H.phaseAt z) * fderiv ℝ H.phaseAt z (direction (d := 3) i)) • F i z :=
      (cut_continuous ho (((hφ.continuous_deriv (by simp)).comp_continuousOn
        H.phase_open.continuousOn).mul (open_deriv H.phase_open _)) (hF i).continuous
          (hFt i)).integrable_of_hasCompactSupport (cut_compact (hFk i))
    simp only [G,Finset.smul_sum]
    rw [integral_finsetSum _ fun i _ => hi i]
    have hp (i) := H.phase_parts hφ (hF i) (hFk i) (hFt i) (direction (d := 3) i)
    rw [Finset.sum_congr rfl fun i _ => hp i,Finset.sum_neg_distrib,neg_eq_zero,
      ← integral_finsetSum _ fun i _ => hi' i]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    beta_reduce
    by_cases hz' : z ∈ openStrip W.a W.b
    · have h₁ : ∑ i, (deriv φ (H.phaseAt z) * fderiv ℝ H.phaseAt z (direction (d := 3) i)) •
          F i z = (deriv φ (H.phaseAt z) *
            ∑ i, V i z * fderiv ℝ H.phaseAt z (direction (d := 3) i)) • f z := by
        rw [Finset.mul_sum,Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ • V i z • f z = _
        rw [smul_smul]
        congr 1
        ring
      rw [h₁,hw z hz',mul_zero,zero_smul]
      rfl
    · exact Finset.sum_eq_zero fun i _ => by rw [hz i fun h => hz' (ht i h),smul_zero]
  exact congrFun ((hc.ae_eq_iff_eq volume continuous_const).mp h₀) s

end Face
end Curvature.ProductSlab
