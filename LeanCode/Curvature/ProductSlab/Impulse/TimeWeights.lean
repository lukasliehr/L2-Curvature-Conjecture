import Curvature.ProductSlab.Impulse.CutPath
import Curvature.ProductSlab.Impulse.StripLinear

/-!
# Cuts of weak wave equations in time

For `st:fd161-1:impulse-tests`. The equations `∂_tφ = nW` and `□φ = f` are tested with `θ(t)ψ`. The
resulting identities hold for all smooth θ, hence with the step `χ_s` in place of θ and with the
traces at `t = s` as boundary terms. No approximation by smooth waves is needed.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open LineDeriv (lineDerivOp_add)
open Restart.Completed (mulTest mulTest_apply test_deriv)
open Wave (Point)
open Wave.Normal

section Line

variable {S : ℝ}

theorem mask_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (f : ℝ → E) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∫ s, mask ℂ s t • f s ∂stripTime 0 S = ∫ s in (0:ℝ)..t, f s := by
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  have he : (fun s => mask ℂ s t • f s) = (Iic t).indicator f := by
    funext s
    by_cases hs : s ≤ t
    · rw [mask_of_le hs,one_smul,indicator_of_mem (mem_Iic.mpr hs)]
    · rw [mask_of_lt (not_le.mp hs),zero_smul,indicator_of_notMem (mt mem_Iic.mp hs)]
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,show Icc (0:ℝ) S ∩ Iic t = Icc (0:ℝ) t from Set.ext fun s =>
      ⟨fun hs => ⟨hs.1.1,hs.2⟩,fun hs => ⟨⟨hs.1,hs.2.trans ht.2⟩,hs.2⟩⟩]

theorem tail_continuous {b : ℝ → ℂ} (hb : Integrable b (stripTime 0 S)) :
    Continuous fun r => ∫ t, mask ℂ r t • b t ∂stripTime 0 S := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  refine continuousAt_of_dominated (bound := fun t => ‖b t‖) (.of_forall fun q => ?_)
    (.of_forall fun q => .of_forall fun t => ?_) hb.norm ?_
  · exact ((mask_joint (𝕜 := ℂ)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.smul hb.1
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mask_norm q t)
  · have h : ∀ᵐ t ∂stripTime 0 S, t ∉ id ⁻¹' {r} :=
      measure_eq_zero_iff_ae_notMem.mp (time_level (S := S) r)
    filter_upwards [h] with t ht
    have ht' : t ≠ r := ht
    refine (continuousAt_const (y := mask ℂ r t • b t)).congr ?_
    filter_upwards [mask_birth (𝕜 := ℂ) ht'] with q hq
    rw [hq]

/-- An identity for all smooth weights in time holds for the step functions. -/
theorem tail_identity (hS : 0 < S) {a b : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 S))
    (hb : Integrable b (stripTime 0 S))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ →
      ∫ t, θ t • b t ∂stripTime 0 S = -∫ t, deriv θ t • a t ∂stripTime 0 S)
    {s : ℝ} (hs : s ∈ Icc 0 S) : ∫ t, mask ℂ s t • b t ∂stripTime 0 S = -a s := by
  set B : ℝ → ℂ := fun r => ∫ t, mask ℂ r t • b t ∂stripTime 0 S with hB
  have hc : Continuous B := tail_continuous hb
  have ha' : Integrable a (stripTime 0 S) := ha.integrableOn_Icc
  have key (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) :
      ∫ r, ζ r • (B r + a r) ∂stripTime 0 S = 0 := by
    have hd (t : ℝ) : HasDerivAt (fun t => ∫ r in (0:ℝ)..t, ζ r) (ζ t) t :=
      (hζ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hθ' : deriv (fun t => ∫ r in (0:ℝ)..t, ζ r) = ζ := funext fun t => (hd t).deriv
    have hθ : ContDiff ℝ ∞ fun t => ∫ r in (0:ℝ)..t, ζ r :=
      contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,by rwa [hθ']⟩
    have he := h _ hθ
    rw [hθ'] at he
    have hζi : Integrable ζ (stripTime 0 S) := hζ.continuous.integrableOn_Icc
    have hi : Integrable (fun p : ℝ × ℝ => mask ℂ p.1 p.2 • (ζ p.1 • b p.2))
        ((stripTime 0 S).prod (stripTime 0 S)) :=
      (hζi.smul_prod hb).bdd_smul 1 (mask_joint (𝕜 := ℂ)).aestronglyMeasurable
        (.of_forall fun p => mask_norm p.1 p.2)
    have hs := integral_integral_swap (f := fun r t => mask ℂ r t • (ζ r • b t)) hi
    have h₁ (r : ℝ) : ∫ t, mask ℂ r t • (ζ r • b t) ∂stripTime 0 S = ζ r • B r := by
      rw [hB,← integral_smul]
      exact integral_congr_ae (.of_forall fun t => smul_comm _ _ _)
    have h₂ : ∫ t, (∫ r, mask ℂ r t • (ζ r • b t) ∂stripTime 0 S) ∂stripTime 0 S =
        ∫ t, (∫ r in (0:ℝ)..t, ζ r) • b t ∂stripTime 0 S := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [mask_integral (fun r => ζ r • b t) ht,intervalIntegral.integral_smul_const]
    have h₃ : ∫ r, ζ r • B r ∂stripTime 0 S = -∫ t, ζ t • a t ∂stripTime 0 S := by
      rw [← he,← h₂,← hs]
      exact integral_congr_ae (.of_forall fun r => (h₁ r).symm)
    have i₁ : Integrable (fun r => ζ r • B r) (stripTime 0 S) :=
      (hζ.continuous.smul hc).integrableOn_Icc
    have i₂ : Integrable (fun r => ζ r • a r) (stripTime 0 S) :=
      (hζ.continuous.continuousOn.smul ha).integrableOn_Icc
    simp only [smul_add]
    rw [integral_add i₁ i₂,h₃,neg_add_cancel]
  have hz : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 S → B r + a r = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun ζ hζ _ hs => ?_
    · exact (((hc.integrableOn_Icc : IntegrableOn B (Icc 0 S) volume).add
        ha').locallyIntegrableOn).mono_set Ioo_subset_Icc_self
    · rw [← key ζ hζ]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun hx => hr (Ioo_subset_Icc_self (hs hx)),zero_smul]
  have he : B =ᵐ[volume.restrict (Icc 0 S)] fun r => -a r := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [hz] with r hr hm
    exact eq_neg_of_add_eq_zero_left (hr hm)
  exact Measure.eqOn_Icc_of_ae_eq (μ := volume) hS.ne he hc.continuousOn ha.neg hs

end Line

section Weights

variable {a b Λ : ℝ} {O : Opens (Point 3)} {θ : ℝ → ℝ}

theorem smooth_time (hθ : ContDiff ℝ ∞ θ) :
    ContDiffOn ℝ ∞ (fun p : Point 3 => θ p.1) (O : Set (Point 3)) :=
  (hθ.comp contDiff_fst).contDiffOn

/-- The test `θ(t)ψ`. -/
def timed (hθ : ContDiff ℝ ∞ θ) (ψ : 𝓓(O, ℝ)) : 𝓓(O, ℝ) := mulTest (smooth_time hθ) ψ

theorem timed_apply (hθ : ContDiff ℝ ∞ θ) (ψ : 𝓓(O, ℝ)) (p : Point 3) :
    timed hθ ψ p = θ p.1 * ψ p := rfl

theorem timed_fderiv (hθ : ContDiff ℝ ∞ θ) (ψ : 𝓓(O, ℝ)) (v p : Point 3) :
    (∂_{v} (timed hθ ψ) : 𝓓(O, ℝ)) p =
      deriv θ p.1 * v.1 * ψ p + θ p.1 * (∂_{v} ψ : 𝓓(O, ℝ)) p := by
  rw [test_deriv,test_deriv]
  have h₁ : HasFDerivAt (fun q : Point 3 => θ q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv θ p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ Space)) p :=
    ((hθ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_fst
  have h₂ := (ψ.contDiff.differentiable (by simp) p).hasFDerivAt
  have h₃ : HasFDerivAt (timed hθ ψ) _ p := h₁.mul h₂
  rw [h₃.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

theorem timed_time (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ (deriv θ)) (ψ : 𝓓(O, ℝ)) :
    (∂_{direction (d := 3) 0} (timed hθ ψ) : 𝓓(O, ℝ)) =
      timed hθ' ψ + timed hθ (∂_{direction (d := 3) 0} ψ : 𝓓(O, ℝ)) := by
  ext p
  rw [timed_fderiv]
  change _ = deriv θ p.1 * ψ p + θ p.1 * _
  rw [show (direction (d := 3) 0).1 = 1 from rfl,mul_one]

theorem timed_space (hθ : ContDiff ℝ ∞ θ) (ψ : 𝓓(O, ℝ)) (i : Fin 3) :
    (∂_{direction (d := 3) i.succ} (timed hθ ψ) : 𝓓(O, ℝ)) =
      timed hθ (∂_{direction (d := 3) i.succ} ψ : 𝓓(O, ℝ)) := by
  ext p
  rw [timed_fderiv,timed_apply,show (direction (d := 3) i.succ).1 = 0 from rfl,mul_zero,zero_mul,
    zero_add]

theorem timed_mul (hθ : ContDiff ℝ ∞ θ) {m : Point 3 → ℝ} (hm : ContDiffOn ℝ ∞ m O)
    (ψ : 𝓓(O, ℝ)) : mulTest hm (timed hθ ψ) = timed hθ (mulTest hm ψ) := by
  ext p
  simp only [timed_apply,mulTest_apply]
  ring

theorem timed_add (hθ : ContDiff ℝ ∞ θ) (ψ χ : 𝓓(O, ℝ)) :
    timed hθ (ψ + χ) = timed hθ ψ + timed hθ χ := by
  ext p
  exact mul_add _ _ _

theorem timed_sum {ι : Type*} (hθ : ContDiff ℝ ∞ θ) (s : Finset ι) (ψ : ι → 𝓓(O, ℝ)) :
    timed hθ (∑ i ∈ s, ψ i) = ∑ i ∈ s, timed hθ (ψ i) :=
  map_sum (AddMonoidHom.mk' (timed hθ) (timed_add hθ)) ψ s

theorem timed_sub (hθ : ContDiff ℝ ∞ θ) (ψ χ : 𝓓(O, ℝ)) :
    timed hθ (ψ - χ) = timed hθ ψ - timed hθ χ :=
  map_sub (AddMonoidHom.mk' (timed hθ) (timed_add hθ)) ψ χ

/-- The formal adjoint of the wave operator on a test with a time weight. -/
theorem timed_flow (N : NormalMetric a b Λ) (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ (deriv θ)) (ψ : 𝓓(O, ℝ)) :
    N.flowTest hO (timed hθ ψ) = timed hθ (N.flowTest hO ψ) -
      (∂_{direction (d := 3) 0} (timed hθ' (mulTest (N.smooth_μ' hO) ψ)) : 𝓓(O, ℝ)) -
      timed hθ' (mulTest (N.smooth_μ' hO) (∂_{direction (d := 3) 0} ψ : 𝓓(O, ℝ))) := by
  have hm : mulTest (N.smooth_μ' hO) (timed hθ' ψ + timed hθ (∂_{direction (d := 3) 0} ψ)) =
      timed hθ' (mulTest (N.smooth_μ' hO) ψ) +
        timed hθ (mulTest (N.smooth_μ' hO) (∂_{direction (d := 3) 0} ψ : 𝓓(O, ℝ))) := by
    rw [← timed_mul,← timed_mul]
    ext p
    exact mul_add _ _ _
  unfold NormalMetric.flowTest
  simp only [timed_space,timed_mul]
  rw [timed_time hθ hθ' ψ,hm,lineDerivOp_add,timed_time hθ hθ',timed_sub,timed_sum]
  simp only [timed_sum]
  abel

end Weights

section Level

variable {S Λ : ℝ} {u φ W f : ℝ → Space → ℂ} {θ : ℝ → ℝ}

/-- The pairing with a function on the space at the time t. -/
def level (k : ℝ × Space → ℝ) (u : ℝ → Space → ℂ) (t : ℝ) : ℂ := ∫ x, k (t,x) • u t x

theorem level_timed (hθ : ContDiff ℝ ∞ θ) (ψ : 𝓓(openStrip 0 S, ℝ)) (t : ℝ) :
    level (timed hθ ψ) u t = θ t • level ψ u t := by
  rw [level,level,← integral_smul]
  exact integral_congr_ae (.of_forall fun x => mul_smul _ _ _)

theorem level_pair (hu : SourceCurve 0 S u) (ψ : 𝓓(openStrip 0 S, ℝ)) :
    Integrable (level ψ u) (stripTime 0 S) ∧
      stripDist 0 S u ψ = ∫ t, level ψ u t ∂stripTime 0 S := by
  obtain ⟨g,hg⟩ := hu.joint
  refine ⟨(joint_pairing hg (hu.locally hg) ψ).1.integrableOn,(hu.apply ψ).trans ?_⟩
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have hz : ψ (t,x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    ht (Ioo_subset_Icc_self (ψ.tsupport_subset h).1)
  change ψ (t,x) • u t x = 0
  rw [hz,zero_smul]

theorem timed_pair (hu : SourceCurve 0 S u) (hθ : ContDiff ℝ ∞ θ) (ψ : 𝓓(openStrip 0 S, ℝ)) :
    Integrable (fun t => θ t • level ψ u t) (stripTime 0 S) ∧
      stripDist 0 S u (timed hθ ψ) = ∫ t, θ t • level ψ u t ∂stripTime 0 S := by
  have h := level_pair hu (timed hθ ψ)
  exact ⟨h.1.congr (.of_forall fun t => level_timed hθ ψ t),
    h.2.trans (integral_congr_ae (.of_forall fun t => level_timed hθ ψ t))⟩

/-- Pairings of a continuous curve with a test are continuous in time. -/
theorem level_continuous (hu : LocalCurve 0 S u) (ψ : 𝓓(openStrip 0 S, ℝ)) :
    ContinuousOn (level ψ u) (Icc 0 S) := by
  obtain ⟨C,r,hC⟩ := test_strip_cylinder ψ
  have hv : LocalCurve 0 S fun t x => ψ (t,x) • u t x := hu.smul ψ.continuous.continuousOn
  have he (t : ℝ) : level ψ u t = ∫ x in ball 0 r, ψ (t,x) • u t x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h := hC (t,x)
    rw [indicator_of_notMem fun hm => hx hm.2,nonpos_iff_eq_zero,enorm_eq_zero] at h
    rw [h,zero_smul]
  intro t₀ ht₀
  change Tendsto (fun t => level ψ u t) (𝓝[Icc 0 S] t₀) (𝓝 (level ψ u t₀))
  simp only [he]
  refine tendsto_integral_of_L1' (F := fun t x => ψ (t,x) • u t x) _ ((hv.memLp t₀ ht₀ r).1) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hv.memLp t ht r).integrable one_le_two
  · have h₁ := hv.tendsto r t₀ ht₀
    have h₂ := ENNReal.Tendsto.mul_const (b := (volume.restrict (ball (0 : Space) r)) univ ^
      (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)) h₁ (.inr (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num) (measure_ne_top _ _)))
    rw [zero_mul] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      ((hv.memLp t ht r).1.sub (hv.memLp t₀ ht₀ r).1)

variable {N : NormalMetric 0 S Λ} (h : WaveEquation N φ W f) (hφ : LocalCurve 0 S φ)
    (hW : LocalCurve 0 S W) (ψ : 𝓓(openStrip 0 S, ℝ)) {s : ℝ} (hs : s ∈ Icc 0 S)

include h hφ hW hs

/-- The position equation on the times after s. -/
theorem cut_time : ∫ t, mask ℂ s t • (level (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ)) φ t
      + level ψ (fun t x => N.n (t,x) • W t x) t) ∂stripTime 0 S = -level ψ φ s := by
  have hn : LocalCurve 0 S fun t x => N.n (t,x) • W t x := hW.smul N.smooth_n.continuousOn
  have i₁ := level_pair hφ.source (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ))
  have i₂ := level_pair hn.source ψ
  refine tail_identity N.lt (level_continuous hφ ψ) (i₁.1.add i₂.1) (fun θ hθ => ?_) hs
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp hθ).2
  have j₁ := timed_pair hφ.source hθ (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ))
  have j₂ := timed_pair hn.source hθ ψ
  have j₃ := timed_pair hφ.source hθ' ψ
  have he := congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) => T (timed hθ ψ)) h.time
  change (∂_{direction (d := 3) 0} (stripDist 0 S φ) : 𝓓'(openStrip 0 S, ℂ)) (timed hθ ψ) =
    stripDist 0 S (fun t x => N.n (t,x) • W t x) (timed hθ ψ) at he
  rw [deriv_apply,map_neg,timed_time hθ hθ',map_add,j₃.2,j₁.2,j₂.2] at he
  simp only [Pi.add_apply,smul_add]
  rw [integral_add j₁.1 j₂.1,← he]
  ring

/-- The wave equation on the times after s. -/
theorem cut_box (hf : SourceCurve 0 S f) :
    let χ := mulTest (N.metricOn strip_sub).smooth_inv_density ψ
    ∫ t, mask ℂ s t • (level (N.flowTest strip_sub χ) φ t - level ψ f t) ∂stripTime 0 S =
      -(level (mulTest (N.smooth_μ' strip_sub) χ) (fun t x => N.n (t,x) • W t x) s -
        level (mulTest (N.smooth_μ' strip_sub)
          (∂_{direction (d := 3) 0} χ : 𝓓(openStrip 0 S, ℝ))) φ s) := by
  intro χ
  have hn : LocalCurve 0 S fun t x => N.n (t,x) • W t x := hW.smul N.smooth_n.continuousOn
  have i₁ := level_pair hφ.source (N.flowTest strip_sub χ)
  have i₂ := level_pair hf ψ
  refine tail_identity N.lt ((level_continuous hn _).sub (level_continuous hφ _))
    (i₁.1.sub i₂.1) (fun θ hθ => ?_) hs
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp hθ).2
  have j₁ := timed_pair hφ.source hθ (N.flowTest strip_sub χ)
  have j₂ := timed_pair hf hθ ψ
  have j₃ := timed_pair hn.source hθ' (mulTest (N.smooth_μ' strip_sub) χ)
  have j₄ := timed_pair hφ.source hθ' (mulTest (N.smooth_μ' strip_sub)
    (∂_{direction (d := 3) 0} χ : 𝓓(openStrip 0 S, ℝ)))
  have he := congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) => T (timed hθ ψ)) h.box
  change N.box strip_sub (stripDist 0 S φ) (timed hθ ψ) = stripDist 0 S f (timed hθ ψ) at he
  rw [N.box_apply,timed_mul,timed_flow N strip_sub hθ hθ',map_sub,map_sub,j₁.2,j₂.2,j₄.2] at he
  have hd := congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) => T
    (timed hθ' (mulTest (N.smooth_μ' strip_sub) χ))) h.time
  change (∂_{direction (d := 3) 0} (stripDist 0 S φ) : 𝓓'(openStrip 0 S, ℂ)) _ =
    stripDist 0 S (fun t x => N.n (t,x) • W t x) _ at hd
  rw [deriv_apply,map_neg,j₃.2] at hd
  simp only [Pi.sub_apply,smul_sub]
  rw [integral_sub j₁.1 j₂.1,integral_sub j₃.1 j₄.1,← hd,← he]
  ring

end Level

end Curvature.ProductSlab.Impulse
