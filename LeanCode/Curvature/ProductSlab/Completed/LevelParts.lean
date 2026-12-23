import Curvature.ProductSlab.Completed.LevelContinuity
import Curvature.Measure.Coarea.NullTransport.Adjoint

/-!
# Trace estimate and integration by parts on every level

For `st:fd160-1:face-limit`. The divergence theorem on the slab is applied to `φ(u)GY` with a
function φ of the label, and the volume is disintegrated over the levels. If Y is tangent to the
levels this gives `∫ (YG + G(div Y - Y log b)) dν_s = 0` for almost every s, hence for every s by
continuity. For the unit normal T and optical u, where `Tu = 1/b`, monotone steps φ
give `|∫ G dν_s| ≤ ∫ |TG + G div T| dV` on every level.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open Harmonic (X)

section Line

variable {m : ℝ → ℂ}

/-- The value of a continuous function is bounded by its integrals against derivatives of
smooth steps. -/
theorem step_bound (hm : Continuous m) {C : ℝ} (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
    (∀ x, φ x ∈ Icc (0:ℝ) 1) → HasCompactSupport (deriv φ) → ‖∫ x, deriv φ x • m x‖ ≤ C)
    (s : ℝ) : ‖m s‖ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hm.continuousAt (x := s)) ε hε
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let φ := fun x => Real.smoothTransition ((x - s) / r)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hmono : Monotone φ := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy s) hr.le)
  have hz {x : ℝ} (hx : x ∉ Icc s (s + r)) : deriv φ x = 0 := by
    rw [mem_Icc,not_and_or,not_le,not_le] at hx
    rcases hx with hx | hx
    · have he : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hy)) hr.le)
      rw [he.deriv_eq,deriv_const]
    · have he : φ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        refine Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr ?_)
        have : s + r < y := hy
        linarith
      rw [he.deriv_eq,deriv_const]
  have hs : Function.support (deriv φ) ⊆ Icc s (s + r) := fun x hx => by
    by_contra h
    exact hx (hz h)
  have hk : HasCompactSupport (deriv φ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have h₁ : ∫ x, deriv φ x = 1 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := s - r) (b := s + r)
      (hs.trans fun x hx => ⟨by linarith [hx.1],hx.2⟩),intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hφ.differentiable (by simp)) x) (hc.intervalIntegrable _ _)]
    have e₁ : φ (s + r) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hr).mpr (by linarith))
    have e₂ : φ (s - r) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
    rw [e₁,e₂,sub_zero]
  have i₀ : Integrable (deriv φ) := hc.integrable_of_hasCompactSupport hk
  have i₁ : Integrable fun x => deriv φ x • m x :=
    (hc.smul hm).integrable_of_hasCompactSupport hk.smul_right
  have i₂ : Integrable fun x => deriv φ x • m s := i₀.smul_const _
  have h₂ : m s = (∫ x, deriv φ x • m x) + ∫ x, deriv φ x • (m s - m x) := by
    simp only [smul_sub]
    rw [integral_sub i₂ i₁,integral_smul_const,h₁,one_smul,add_sub_cancel]
  have h₃ : ‖∫ x, deriv φ x • (m s - m x)‖ ≤ ε := by
    refine (norm_integral_le_of_norm_le (i₀.mul_const ε) (.of_forall fun x => ?_)).trans_eq ?_
    · rw [norm_smul,Real.norm_of_nonneg hmono.deriv_nonneg]
      by_cases hx : x ∈ Icc s (s + r)
      · refine mul_le_mul_of_nonneg_left ?_ hmono.deriv_nonneg
        rw [← dist_eq_norm,dist_comm]
        refine (hd ?_).le
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have : r < δ := half_lt_self hδ
        linarith [hx.2]
      · rw [hz hx,zero_mul,zero_mul]
    · rw [integral_mul_const,h₁,one_mul]
  rw [h₂]
  exact (norm_add_le _ _).trans (add_le_add (h φ hφ (fun x =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) hk) h₃)

end Line

section Chain

variable {E H M G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : M → ℝ} {φ : ℝ → G}

theorem c1_comp (hf : IsC1Map I f) (hφ : ContDiff ℝ 1 φ) : IsC1Map I fun p => φ (f p) := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨fun y => φ (F y),U,D.isOpen,D.mem,hφ.comp_contDiffOn D.regular,
    fun z hz hu => congrArg φ (D.agrees z hz hu)⟩

theorem c1_comp_deriv [IsManifold I ∞ M] [FiniteDimensional ℝ E] (hf : IsC1Map I f) {p : M}
    {c : G} (hφ : HasDerivAt φ c (f p)) (v : TangentSpace I p) :
    mvfderiv I (fun q => φ (f q)) p v = mvfderiv I f p v • c := by
  have h := hφ.hasFDerivAt.hasMFDerivAt.comp p (hf.differentiable p).hasMFDerivAt
  exact (DFunLike.congr_fun h.mfderiv v).trans rfl

end Chain

namespace NullSetting

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t u : M → ℝ} {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := X) I g J t P j u) [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : OrthonormalBasis ι ℝ E) {G : M → ℂ} {φ : ℝ → ℝ}

/-- The disintegration over the levels for continuous functions with compact support. -/
theorem level_disintegration (hG : Continuous G) (hk : HasCompactSupport G) (hφ : Continuous φ) :
    ∫ s, φ s • ∫ q : Sheet u s, G q.val ∂h.nuL s =
      ∫ p, (φ (u p) * (h.b p)⁻¹) • G p ∂h.toTemporalSlab.dV a := by
  haveI := (h.toTemporalSlab.dV_properties a).1
  have hu : Continuous u := (scalar_contMDiff h.smooth_u).continuous
  have hb : Continuous h.b := (scalar_contMDiff h.smooth_b).continuous
  have hF : Continuous fun p => (φ (u p) * (h.b p)⁻¹) • G p :=
    ((hφ.comp hu).mul (hb.inv₀ fun p => (h.b_pos p).ne')).smul hG
  have hi : Integrable (fun p => (φ (u p) * (h.b p)⁻¹) • G p) (h.toTemporalSlab.dV a) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hk.isCompact fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport hp,smul_zero])
  have he : ∫ p, (φ (u p) * (h.b p)⁻¹) • G p ∂h.toTemporalSlab.dV a = ∫ s, ∫ q : Sheet u s,
      h.b q.val • (φ (u q.val) * (h.b q.val)⁻¹) • G q.val ∂h.nuL s :=
    ((h.volume_disintegration a).complex hF.measurable hi).2.2.2.2.2
  rw [he]
  congr 1
  funext s
  rw [← integral_smul]
  congr 1
  funext q
  rw [smul_smul,q.property,mul_left_comm,mul_inv_cancel₀ (h.b_pos _).ne',mul_one]

/-- A continuous function whose integrals against all functions of the label vanish has integral
zero over every level. -/
theorem level_integral_zero (hG : Continuous G) (hk : HasCompactSupport G)
    (ht : ∀ p ∈ tsupport G, t p ∈ interior J.carrier) (h₀ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      ∫ p, (φ (u p) * (h.b p)⁻¹) • G p ∂h.toTemporalSlab.dV a = 0) (s : ℝ) :
    ∫ q : Sheet u s, G q.val ∂h.nuL s = 0 := by
  have hc := h.nuL_integral_continuous hG hk ht
  have hz : (fun s => ∫ q : Sheet u s, G q.val ∂h.nuL s) =ᵐ[volume] fun _ => 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun φ hφ _ => by
      rw [h.level_disintegration a hG hk hφ.continuous]
      exact h₀ φ hφ
  exact congrFun ((hc.ae_eq_iff_eq volume continuous_const).mp hz) s

theorem level_integral_bound (hG : Continuous G) (hk : HasCompactSupport G)
    (ht : ∀ p ∈ tsupport G, t p ∈ interior J.carrier) {C : ℝ} (h₀ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∀ x, φ x ∈ Icc (0:ℝ) 1) →
        ‖∫ p, (deriv φ (u p) * (h.b p)⁻¹) • G p ∂h.toTemporalSlab.dV a‖ ≤ C) (s : ℝ) :
    ‖∫ q : Sheet u s, G q.val ∂h.nuL s‖ ≤ C := by
  refine step_bound (h.nuL_integral_continuous hG hk ht) (fun φ hφ hb _ => ?_) s
  rw [h.level_disintegration a hG hk (hφ.continuous_deriv (by simp))]
  exact h₀ φ hφ hb

variable (hatlas : HasChartExtensions I I (id : M → M)) {t₁ t₂ : J} (hs : t₁.val < t₂.val)
include hatlas hs

/-- The divergence theorem without cap terms for a factor with compact support in the open slab. -/
theorem interior_parts {Y : ∀ p : M, TangentSpace I p} (hY : IsC1Field I Y) (hG : IsC1Map I G)
    (hk : HasCompactSupport G) (ht : tsupport G ⊆ t ⁻¹' Ioo t₁.val t₂.val) {w : M → ℂ}
    (hw : IsC1Map I w) : ∫ p, G p * mvfderiv I w p (Y p) ∂h.toTemporalSlab.dV a =
      -∫ p, w p * (mvfderiv I G p (Y p) + (divergence h.metric.toSmoothMetric Y p : ℂ) * G p)
        ∂h.toTemporalSlab.dV a := by
  have hc : t ⁻¹' Ioo t₁.val t₂.val ⊆ t ⁻¹' Icc t₁.val t₂.val := preimage_mono Ioo_subset_Icc_self
  have hK : IsCompact (tsupport G ∩ tsupport w ∩ t ⁻¹' Icc t₁.val t₂.val) :=
    hk.isCompact.of_isClosed_subset (((isClosed_tsupport G).inter (isClosed_tsupport w)).inter
      (isClosed_Icc.preimage h.clock.continuous)) fun p hp => hp.1.1
  obtain ⟨-,-,-,he⟩ := h.toTemporalSlab.volume_parts hatlas hs a (EuclideanSpace.basisFun (Fin 3) ℝ)
    hY hG hw hK
  have hz {p : M} (hp : p ∉ t ⁻¹' Icc t₁.val t₂.val) : p ∉ tsupport G := fun hq => hp (hc (ht hq))
  have hcap (r : J) (hr : r.val ∉ Ioo t₁.val t₂.val) (q : P r) : G (j r q) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hq => hr ?_
    have := ht hq
    rwa [mem_preimage,h.toTemporalSlab.level r q] at this
  simp only [hcap t₂ (fun h => lt_irrefl _ h.2),hcap t₁ (fun h => lt_irrefl _ h.1),zero_mul,
    integral_zero,sub_self,add_zero] at he
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (hz hp),zero_mul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (hz hp),along_zero (hz hp),mul_zero,add_zero,
        mul_zero]] at he

omit [TopologicalSpace M] hatlas hs [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] in
theorem slab_interior : t ⁻¹' Ioo t₁.val t₂.val ⊆ {p | t p ∈ interior J.carrier} := fun p hp =>
  interior_mono (J.connected.out t₁.property t₂.property) (by rwa [interior_Icc])

/-- The trace estimate on every level of an optical function. -/
theorem level_trace (ho : h.Optical) (hG : IsC1Map I G) (hk : HasCompactSupport G)
    (ht : tsupport G ⊆ t ⁻¹' Ioo t₁.val t₂.val) (s : ℝ) :
    ‖∫ q : Sheet u s, G q.val ∂h.nuL s‖ ≤ ∫ p, ‖mvfderiv I G p (h.T p) +
      (divergence h.metric.toSmoothMetric h.T p : ℂ) * G p‖ ∂h.toTemporalSlab.dV a := by
  haveI := (h.toTemporalSlab.dV_properties a).1
  refine h.level_integral_bound a hG.continuous hk (fun p hp => slab_interior (ht hp))
    (fun φ hφ hb => ?_) s
  have hφ' : ContDiff ℝ 1 fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
  have hw : IsC1Map I fun p => (φ (u p) : ℂ) := c1_comp (φ := fun x => (φ x : ℂ)) h.smooth_u.map hφ'
  have hd (p : M) : mvfderiv I (fun p => (φ (u p) : ℂ)) p (h.T p) =
      ((deriv φ (u p) * (h.b p)⁻¹ : ℝ) : ℂ) := by
    have h₁ : HasDerivAt (fun x => (φ x : ℂ)) ((deriv φ (u p) : ℝ) : ℂ) (u p) :=
      ((hφ.differentiable (by simp)) (u p)).hasDerivAt.ofReal_comp
    rw [c1_comp_deriv h.smooth_u.map h₁,show mvfderiv I u p (h.T p) = (h.b p)⁻¹ from ho p,
      Complex.real_smul,mul_comm (deriv φ (u p))]
    push_cast
    ring
  have he := h.interior_parts a hatlas hs h.smooth_T.c1 hG hk ht hw
  simp only [hd] at he
  have he' : ∫ p, (deriv φ (u p) * (h.b p)⁻¹) • G p ∂h.toTemporalSlab.dV a =
      -∫ p, (φ (u p) : ℂ) * (mvfderiv I G p (h.T p) +
        (divergence h.metric.toSmoothMetric h.T p : ℂ) * G p) ∂h.toTemporalSlab.dV a := by
    rw [← he]
    exact integral_congr_ae (.of_forall fun p => (Complex.real_smul).trans (mul_comm _ _))
  have hc : Continuous fun p => mvfderiv I G p (h.T p) +
      (divergence h.metric.toSmoothMetric h.T p : ℂ) * G p :=
    (hG.continuous_along h.smooth_T.c1).add ((Complex.continuous_ofReal.comp
      (continuous_divergence h.metric.toSmoothMetric hatlas h.smooth_T.c1)).mul hG.continuous)
  have hcs : HasCompactSupport fun p => mvfderiv I G p (h.T p) +
      (divergence h.metric.toSmoothMetric h.T p : ℂ) * G p :=
    HasCompactSupport.intro hk.isCompact fun p hp => by
      rw [along_zero hp,image_eq_zero_of_notMem_tsupport hp,mul_zero,add_zero]
  rw [he',norm_neg]
  refine norm_integral_le_of_norm_le (hc.integrable_of_hasCompactSupport hcs).norm
    (.of_forall fun p => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (hb _).1]
  exact (hb _).2

/-- The divergence on the levels for `n dt dA_t` of a field tangent to the levels. -/
theorem level_divergence {Y : ∀ p : M, TangentSpace I p} (hY : IsC1Field I Y)
    (hu : ∀ p, mvfderiv I u p (Y p) = 0) (hG : IsC1Map I G)
    (hk : HasCompactSupport G) (ht : tsupport G ⊆ t ⁻¹' Ioo t₁.val t₂.val) (s : ℝ) :
    ∫ q : Sheet u s, (mvfderiv I G q.val (Y q.val) +
      ((divergence h.metric.toSmoothMetric Y q.val -
        mvfderiv I (fun p => Real.log (h.b p)) q.val (Y q.val) : ℝ) : ℂ) * G q.val) ∂h.nuL s =
          0 := by
  have hb : IsC1Map I fun p => Real.log (h.b p) := h.smooth_b.map.log fun p => (h.b_pos p).ne'
  have hc : Continuous fun p => mvfderiv I G p (Y p) + ((divergence h.metric.toSmoothMetric Y p -
      mvfderiv I (fun p => Real.log (h.b p)) p (Y p) : ℝ) : ℂ) * G p :=
    (hG.continuous_along hY).add ((Complex.continuous_ofReal.comp
      ((continuous_divergence h.metric.toSmoothMetric hatlas hY).sub
        (hb.continuous_along hY))).mul hG.continuous)
  have hz {p : M} (hp : p ∉ tsupport G) : mvfderiv I G p (Y p) +
      ((divergence h.metric.toSmoothMetric Y p -
        mvfderiv I (fun p => Real.log (h.b p)) p (Y p) : ℝ) : ℂ) * G p = 0 := by
    rw [along_zero hp,image_eq_zero_of_notMem_tsupport hp,mul_zero,add_zero]
  have hcs := HasCompactSupport.intro hk.isCompact fun p hp => hz hp
  have hsup : tsupport (fun p => mvfderiv I G p (Y p) + ((divergence h.metric.toSmoothMetric Y p -
      mvfderiv I (fun p => Real.log (h.b p)) p (Y p) : ℝ) : ℂ) * G p) ⊆ tsupport G :=
    closure_minimal (fun p hp => by_contra fun hq => hp (hz hq)) (isClosed_tsupport G)
  let a := stdOrthonormalBasis ℝ E
  refine h.level_integral_zero a hc hcs (fun p hp => slab_interior (ht (hsup hp)))
    (fun φ hφ => ?_) s
  let ρ := fun p => (Real.exp (-Real.log (h.b p)) : ℂ)
  have hρ : IsC1Map I ρ := c1_comp (φ := fun x => (Real.exp (-x) : ℂ)) hb
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg))
  have hρ' (p : M) : ρ p = ((h.b p)⁻¹ : ℝ) := by
    change ((Real.exp (-Real.log (h.b p)) : ℝ) : ℂ) = _
    rw [Real.exp_neg,Real.exp_log (h.b_pos p)]
  have hdρ (p : M) : mvfderiv I ρ p (Y p) =
      -((mvfderiv I (fun p => Real.log (h.b p)) p (Y p) * (h.b p)⁻¹ : ℝ) : ℂ) := by
    have h₁ : HasDerivAt (fun x : ℝ => (Real.exp (-x) : ℂ))
        ((-(h.b p)⁻¹ : ℝ) : ℂ) (Real.log (h.b p)) := by
      have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-(h.b p)⁻¹) (Real.log (h.b p)) := by
        have h₃ := (hasDerivAt_neg (Real.log (h.b p))).exp
        rwa [Real.exp_neg,Real.exp_log (h.b_pos p),mul_neg_one] at h₃
      exact h₂.ofReal_comp
    refine (c1_comp_deriv hb h₁ (Y p)).trans ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have hφ' : ContDiff ℝ 1 fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
  have hw : IsC1Map I fun p => (φ (u p) : ℂ) := c1_comp (φ := fun x => (φ x : ℂ)) h.smooth_u.map hφ'
  have hd (p : M) : mvfderiv I (fun p => (φ (u p) : ℂ)) p (Y p) = 0 := by
    have h₁ : HasDerivAt (fun x => (φ x : ℂ)) ((deriv φ (u p) : ℝ) : ℂ) (u p) :=
      ((hφ.differentiable (by simp)) (u p)).hasDerivAt.ofReal_comp
    rw [c1_comp_deriv h.smooth_u.map h₁,hu,zero_smul]
  have hsρ : tsupport (fun p => G p * ρ p) ⊆ tsupport G := tsupport_mul_subset_left
  have he := h.interior_parts a hatlas hs hY (hG.mul hρ) hk.mul_right (hsρ.trans ht) hw
  simp only [hd,mul_zero,integral_zero] at he
  refine Eq.trans ?_ (neg_eq_zero.mp he.symm)
  refine integral_congr_ae (.of_forall fun p => ?_)
  beta_reduce
  rw [hG.mul_deriv hρ p (Y p),hdρ p,hρ' p,Complex.real_smul]
  push_cast
  ring

end NullSetting
end Curvature.Coarea
