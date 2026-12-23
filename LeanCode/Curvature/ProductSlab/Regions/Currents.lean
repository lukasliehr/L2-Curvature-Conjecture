import Curvature.ProductSlab.Regions.Limits
import Curvature.ProductSlab.Regions.Null
import Curvature.TransportCap.Symbols

/-!
# Optical regions and compactly supported currents

Proposition `st:improve1:fixed:regions`. For a smooth current J on `[r,s] × Σ` with compact support
the divergence theorem on the whole strip is applied to `θ_h(w)J` with the smooth cutoffs θ_h at the
level c. The term `θ_h'(w)dw(J)` is minus a mean of the fluxes through the levels in `[c,c+h]`, so
in the limit `h → 0` it gives the flux `-𝐠(J,ℓ)` through the face.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (sliceVolume)
open Regions (cutoff cutoff_smooth cutoff_deriv bump bump_continuous integral_cutoff)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M}

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
/-- The chain rule for a function of one real variable. -/
theorem diff_comp {I : Time.Domain} {f : ℝ × M → ℝ} {p : ℝ × M} {θ : ℝ → ℝ} {θ' : ℝ}
    (hf : SmoothFunction I E f) (hp : p.1 ∈ I.carrier) (hθ : HasDerivAt θ θ' (f p)) (X : ℝ × E) :
    diff I (fun q => θ (f q)) p X = θ' * diff I f p X := by
  have h₁ := TransportCap.smooth_has hf hp
  have h₂ : HasDerivAt θ θ' (Optical.Slab.coord (chartAt E p.2) f
      (Optical.ClosedData.coords (chartAt E p.2) p)) := by
    rw [coord_apply (mem_chart_source E p.2) f]
    exact hθ
  have h₃ : (diff I (fun q => θ (f q)) p : (ℝ × E) →L[ℝ] ℝ) = θ' • diff I f p :=
    TransportCap.diff_unique (f := fun q => θ (f q)) hp (h₂.comp_hasFDerivWithinAt _ h₁)
  exact congrArg (fun A : (ℝ × E) →L[ℝ] ℝ => A X) h₃

namespace Region

variable (R : P.Region) {J : ℝ × M → ℝ × E}

theorem strip_carrier : R.strip ⊆ P.carrier := prod_mono_left R.interval_subset

/-- **Proposition `st:improve1:fixed:regions`, the geometry of the face.** At every point of the
face of an optical region, in particular on the caps, the tangent space `ker dw` of the level is
transverse to the slice. It is the orthogonal complement of the generator ℓ, which is null, future,
tangent to the level, normalized by `-𝐠(T,ℓ) = 1` and spans the normal line. -/
theorem face_null {Q : P.OpticalFunction} {c : ℝ} (h : R.level = some (Q,c)) {p : ℝ × M}
    (hp : p ∈ R.face) :
    let A := LinearMap.ker (diff (Time.Domain.closedInterval P.pos) Q.w p).toLinearMap
    Q.w p = c ∧ A ⊔ LinearMap.ker (LinearMap.fst ℝ ℝ E) = ⊤ ∧
      (∀ X, X ∈ A ↔ P.slab.metric p X (R.generator p) = 0) ∧ R.generator p ∈ A ∧
      P.slab.metric p (R.generator p) (R.generator p) = 0 ∧
      -P.slab.metric p (P.slab.T p) (R.generator p) = 1 ∧ 0 < (R.generator p).1 ∧
      ∀ V, (∀ X ∈ A, P.slab.metric p X V = 0) ↔ ∃ a : ℝ, V = a • R.generator p := by
  have hp' : p ∈ P.carrier := R.strip_carrier ⟨hp.1,mem_univ _⟩
  have hg : R.generator p = Q.generator p := by rw [generator,h]
  have hc : Q.w p = c := by
    have h₁ := hp.2
    rwa [edge,h] at h₁
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Q.null_level hp'
  have h₇ (X : ℝ × E) : diff (Time.Domain.closedInterval P.pos) Q.w p X = 0 ↔
      P.slab.metric p X (Q.generator p) = 0 := by
    rw [h₁,neg_eq_zero,mul_eq_zero,or_iff_right (Q.positive p hp').ne']
  rw [hg]
  refine ⟨hc,Q.transverse_level hp',h₇,h₂,h₃,h₄,h₅,fun V => ⟨h₆ V,?_⟩⟩
  rintro ⟨a,rfl⟩ X hX
  rw [map_smul,(h₇ X).mp hX,smul_zero]

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The identity for an optical region, with the flux densities `nJ⁰` and `|∇w|⁻¹ dw(J)`. -/
theorem optical_current {Q : P.OpticalFunction} {c : ℝ} (h : R.level = some (Q,c))
    (hJ : SmoothVector (Time.Domain.closedInterval R.lt) J) {K : Set (ℝ × M)} (hK : IsCompact K)
    (h₀ : ∀ p ∈ R.strip, p ∉ K → J p = 0) :
    (∀ τ ∈ Icc R.r R.s, Integrable (fun x => P.slab.n (τ,x) * (J (τ,x)).1)
      (sliceVolume P.slab τ)) ∧
    Integrable (fun p => TransportCap.lapse P.slab Q.w p *
      diff (Time.Domain.closedInterval P.pos) Q.w p (J p)) (Q.faceMeasure c R.r R.s) ∧
    IntegrableOn (R.slab.currentDivergence J) R.strip P.dV ∧
    (∫ x in R.cap R.s, P.slab.n (R.s,x) * (J (R.s,x)).1 ∂sliceVolume P.slab R.s) +
        ∫ p, TransportCap.lapse P.slab Q.w p *
          diff (Time.Domain.closedInterval P.pos) Q.w p (J p) ∂Q.faceMeasure c R.r R.s =
      (∫ x in R.cap R.r, P.slab.n (R.r,x) * (J (R.r,x)).1 ∂sliceVolume P.slab R.r) +
        ∫ p in R.domain, R.slab.currentDivergence J p ∂P.dV := by
  let I := Time.Domain.closedInterval R.lt
  have hw : SmoothFunction I E Q.w := SmoothFunction.mono (I := I)
    (J := Time.Domain.closedInterval P.pos) R.interval_subset Q.smoothFunction
  have hwc : ContinuousOn Q.w R.strip := Q.continuousOn.mono R.strip_carrier
  have hm : MeasurableSet R.strip := R.strip_measurable
  have hK' : IsCompact (K ∩ R.strip) := hK.inter_right (isClosed_Icc.prod isClosed_univ)
  have hC : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hdiv : ContinuousOn (R.slab.currentDivergence J) R.strip := R.divergence_continuousOn hJ
  have hdiv₀ (p) (hp : p ∈ R.strip) (hp' : p ∉ K) : R.slab.currentDivergence J p = 0 :=
    R.slab.divergence_zero hK.isClosed.isOpen_compl hp' (fun q hq hq' => h₀ q ⟨hq',mem_univ _⟩ hq)
      hp.1
  have hdivi : IntegrableOn (R.slab.currentDivergence J) R.strip P.dV :=
    R.integrable_strip hdiv hK hdiv₀
  -- the slope of w along the current
  let F : ℝ × M → ℝ := R.strip.indicator fun p => diff I Q.w p (J p)
  have hFs {p : ℝ × M} (hp : p ∈ R.strip) : F p = diff I Q.w p (J p) := indicator_of_mem hp _
  have hF : ContinuousOn F R.strip := by
    refine ((R.divergence_continuousOn (SmoothVector.smul hw hJ)).sub (hwc.mul hdiv)).congr
      fun p hp => ?_
    rw [hFs hp]
    exact eq_sub_of_add_eq' (R.slab.divergence_smul hw hJ hp.1).symm
  have hF₀ (p) (hp : p ∉ K ∩ R.strip) : F p = 0 := by
    by_cases h' : p ∈ R.strip
    · rw [hFs h',h₀ p h' fun h'' => hp ⟨h'',h'⟩,map_zero]
    · exact indicator_of_notMem h' _
  -- the fluxes through the slices
  have hcap {τ : ℝ} (hτ : τ ∈ Icc R.r R.s) :
      Integrable (fun x => P.slab.n (τ,x) * (J (τ,x)).1) (sliceVolume P.slab τ) :=
    integrable_slice ((R.lapse_slice hτ).mul (R.slice_continuous (R.time_continuousOn hJ) hτ)) hC
      (fun x hx => (congrArg (fun v : ℝ × E => P.slab.n (τ,x) * v.1) (h₀ (τ,x) ⟨hτ,mem_univ _⟩
        fun h' => hx ⟨_,h',rfl⟩)).trans (mul_zero _)) τ
  have hface : ∀ᵐ p ∂Q.faceMeasure c R.r R.s, TransportCap.lapse P.slab Q.w p * F p =
      TransportCap.lapse P.slab Q.w p * diff (Time.Domain.closedInterval P.pos) Q.w p (J p) := by
    filter_upwards [Q.faceMeasure_ae R.nonneg R.lt R.le c] with p hp
    have hp' : p.1 ∈ Icc R.r R.s := Ioo_subset_Icc_self hp.1
    have h₁ : (diff I Q.w p : (ℝ × E) →L[ℝ] ℝ) = diff (Time.Domain.closedInterval P.pos) Q.w p :=
      diff_mono (I := I) (J := Time.Domain.closedInterval P.pos) R.interval_subset
        Q.smoothFunction hp'
    rw [hFs ⟨hp',mem_univ _⟩,h₁]
  have hfl : Integrable (fun p => TransportCap.lapse P.slab Q.w p * F p)
      (Q.faceMeasure c R.r R.s) := OpticalFunction.integrable_flux R.nonneg R.le hK'
    inter_subset_right ((OpticalFunction.lapse_strip R.nonneg R.le).mul hF)
      (fun p hp => by simp only [Pi.mul_apply,hF₀ p hp,mul_zero]) c
  refine ⟨fun τ hτ => hcap hτ,hfl.congr hface,hdivi,?_⟩
  rw [← integral_congr_ae hface]
  -- the identity for the cutoff at width h
  have hid (h : ℝ) : (∫ p in R.strip, cutoff c h (Q.w p) * R.slab.currentDivergence J p ∂P.dV) -
      ∫ p in R.strip, h⁻¹ * bump ((Q.w p - c) / h) * F p ∂P.dV =
        (∫ x, cutoff c h (Q.w (R.s,x)) * (P.slab.n (R.s,x) * (J (R.s,x)).1)
          ∂sliceVolume P.slab R.s) - ∫ x, cutoff c h (Q.w (R.r,x)) *
            (P.slab.n (R.r,x) * (J (R.r,x)).1) ∂sliceVolume P.slab R.r := by
    have hθ : SmoothFunction I E fun p => cutoff c h (Q.w p) := fun χ hχ =>
      (cutoff_smooth c h).comp_contDiffOn (hw χ hχ)
    have h₁ := R.whole_current (SmoothVector.smul hθ hJ) hK fun p hp hp' => by
      simp only [h₀ p hp hp',smul_zero]
    have h₂ : IntegrableOn (fun p => cutoff c h (Q.w p) * R.slab.currentDivergence J p) R.strip
        P.dV := R.integrable_strip (((cutoff_smooth c h).continuous.comp_continuousOn hwc).mul hdiv)
      hK fun p hp hp' => by simp only [hdiv₀ p hp hp',mul_zero]
    have h₃ : IntegrableOn (fun p => h⁻¹ * bump ((Q.w p - c) / h) * F p) R.strip P.dV :=
      R.integrable_strip ((continuousOn_const.mul (bump_continuous.comp_continuousOn
        ((hwc.sub continuousOn_const).div_const h))).mul hF) hK' fun p _ hp => by
          simp only [hF₀ p hp,mul_zero]
    rw [← integral_sub h₂ h₃]
    refine Eq.trans (setIntegral_congr_fun hm fun p hp => ?_) (h₁.trans (congrArg₂ (· - ·)
      (integral_congr_ae (.of_forall fun x => mul_left_comm (P.slab.n (R.s,x))
        (cutoff c h (Q.w (R.s,x))) (J (R.s,x)).1))
      (integral_congr_ae (.of_forall fun x => mul_left_comm (P.slab.n (R.r,x))
        (cutoff c h (Q.w (R.r,x))) (J (R.r,x)).1))))
    have h₄ := R.slab.divergence_smul hθ hJ hp.1
    rw [diff_comp hw hp.1 (cutoff_deriv c h (Q.w p))] at h₄
    refine Eq.trans ?_ h₄.symm
    rw [hFs hp]
    ring
  -- the limits
  have hd : MeasurableSet R.domain := R.closed.1.measurableSet
  have hds : R.domain ⊆ R.strip := fun p hp => ⟨hp.1,mem_univ _⟩
  have hc₁ (τ : ℝ) (x : M) : x ∈ R.cap τ ↔ Q.w (τ,x) ≤ c := by
    rw [cap,h]
    rfl
  have ht₁ := integral_cutoff (μ := P.dV.restrict R.strip) (hwc.aestronglyMeasurable hm) hdivi c hd
    (by filter_upwards [ae_restrict_mem hm] with p hp
        exact ⟨fun h' => (hc₁ _ _).mp h'.2,fun h' => ⟨hp.1,(hc₁ _ _).mpr h'⟩⟩)
  rw [Measure.restrict_restrict hd,inter_eq_left.mpr hds] at ht₁
  have ht₂ := OpticalFunction.flux_limit (Q := Q) R.nonneg R.lt R.le hK' inter_subset_right hF hF₀ c
  have ht₃ {τ : ℝ} (hτ : τ ∈ Icc R.r R.s) : Tendsto (fun h => ∫ x, cutoff c h (Q.w (τ,x)) *
      (P.slab.n (τ,x) * (J (τ,x)).1) ∂sliceVolume P.slab τ) (𝓝[>] 0)
        (𝓝 (∫ x in R.cap τ, P.slab.n (τ,x) * (J (τ,x)).1 ∂sliceVolume P.slab τ)) := by
    have hs : Continuous fun x => Q.w (τ,x) := R.slice_continuous hwc hτ
    exact integral_cutoff (A := R.cap τ) hs.aestronglyMeasurable (hcap hτ) c (by
      rw [show R.cap τ = {x | Q.w (τ,x) ≤ c} from Set.ext (hc₁ τ)]
      exact (isClosed_le hs continuous_const).measurableSet) (.of_forall (hc₁ τ))
  have hlim := tendsto_nhds_unique ((ht₁.sub ht₂).congr hid)
    ((ht₃ (right_mem_Icc.mpr R.lt.le)).sub (ht₃ (left_mem_Icc.mpr R.lt.le)))
  linarith

/-- **Proposition `st:improve1:fixed:regions`, the regional identity.** For a smooth current J on
`[r,s] × Σ` with compact support the four integrals converge absolutely and
`∫_{A_s} -𝐠(J,T) dμ_s + ∫_H -𝐠(J,ℓ) dμ_H = ∫_{A_r} -𝐠(J,T) dμ_r + ∫_Ω D_αJ^α dV`. -/
theorem current_identity (hJ : SmoothVector (Time.Domain.closedInterval R.lt) J)
    {K : Set (ℝ × M)} (hK : IsCompact K) (h₀ : ∀ p ∈ R.strip, p ∉ K → J p = 0) :
    IntegrableOn (fun x => -P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x))) (R.cap R.s)
      (sliceVolume P.slab R.s) ∧
    IntegrableOn (fun x => -P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x))) (R.cap R.r)
      (sliceVolume P.slab R.r) ∧
    Integrable (fun p => -P.slab.metric p (J p) (R.generator p)) R.faceMeasure ∧
    IntegrableOn (R.slab.currentDivergence J) R.domain P.dV ∧
    (∫ x in R.cap R.s, -P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x))
        ∂sliceVolume P.slab R.s) + ∫ p, -P.slab.metric p (J p) (R.generator p) ∂R.faceMeasure =
      (∫ x in R.cap R.r, -P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x))
        ∂sliceVolume P.slab R.r) + ∫ p in R.domain, R.slab.currentDivergence J p ∂P.dV := by
  have ht {τ : ℝ} (hτ : τ ∈ Icc R.r R.s) (x : M) :
      -P.slab.metric (τ,x) (J (τ,x)) (P.slab.T (τ,x)) = P.slab.n (τ,x) * (J (τ,x)).1 :=
    time_flux (R.strip_carrier ⟨hτ,mem_univ _⟩) _
  have hr : R.r ∈ Icc R.r R.s := left_mem_Icc.mpr R.lt.le
  have hs : R.s ∈ Icc R.r R.s := right_mem_Icc.mpr R.lt.le
  simp only [ht hr,ht hs]
  rcases h : R.level with _ | ⟨Q,c⟩
  · obtain ⟨h₁,h₂,-⟩ := R.whole h
    have hC : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hcap {τ : ℝ} (hτ : τ ∈ Icc R.r R.s) :
        Integrable (fun x => P.slab.n (τ,x) * (J (τ,x)).1) (sliceVolume P.slab τ) :=
      integrable_slice ((R.lapse_slice hτ).mul (R.slice_continuous (R.time_continuousOn hJ) hτ))
        hC (fun x hx => (congrArg (fun v : ℝ × E => P.slab.n (τ,x) * v.1) (h₀ (τ,x) ⟨hτ,mem_univ _⟩
          fun h' => hx ⟨_,h',rfl⟩)).trans (mul_zero _)) τ
    have hdiv : IntegrableOn (R.slab.currentDivergence J) R.strip P.dV :=
      R.integrable_strip (R.divergence_continuousOn hJ) hK fun p hp hp' =>
        R.slab.divergence_zero hK.isClosed.isOpen_compl hp'
          (fun q hq hq' => h₀ q ⟨hq',mem_univ _⟩ hq) hp.1
    have h₃ := R.whole_current hJ hK h₀
    rw [h₁,h₁,h₂,R.faceMeasure_whole h]
    simp only [Measure.restrict_univ,integral_zero_measure,add_zero]
    refine ⟨(hcap hs).integrableOn,(hcap hr).integrableOn,integrable_zero_measure,hdiv,?_⟩
    exact (add_sub_cancel _ _).symm.trans (congrArg _ h₃.symm)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := R.optical_current h hJ hK h₀
    have hg : ∀ᵐ p ∂Q.faceMeasure c R.r R.s, TransportCap.lapse P.slab Q.w p *
        diff (Time.Domain.closedInterval P.pos) Q.w p (J p) =
          -P.slab.metric p (J p) (R.generator p) := by
      filter_upwards [Q.faceMeasure_ae R.nonneg R.lt R.le c] with p hp
      rw [generator,h]
      exact (Q.face_flux (R.strip_carrier ⟨Ioo_subset_Icc_self hp.1,mem_univ _⟩) _).symm
    rw [R.faceMeasure_optical h,← integral_congr_ae hg]
    exact ⟨(h₁ _ hs).integrableOn,(h₁ _ hr).integrableOn,h₂.congr hg,
      h₃.mono_set fun p hp => ⟨hp.1,mem_univ _⟩,h₄⟩

/-- The identity for a current which is smooth on the whole product, with its divergence there. -/
theorem current_identity_product (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J)
    {K : Set (ℝ × M)} (hK : IsCompact K) (h₀ : ∀ p ∈ R.strip, p ∉ K → J p = 0) :
    IntegrableOn (P.slab.currentDivergence J) R.domain P.dV ∧
    (∫ x in R.cap R.s, -P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x))
        ∂sliceVolume P.slab R.s) + ∫ p, -P.slab.metric p (J p) (R.generator p) ∂R.faceMeasure =
      (∫ x in R.cap R.r, -P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x))
        ∂sliceVolume P.slab R.r) + ∫ p in R.domain, P.slab.currentDivergence J p ∂P.dV := by
  have h₁ : ∀ᵐ p ∂P.dV.restrict R.domain,
      R.slab.currentDivergence J p = P.slab.currentDivergence J p := by
    have h₂ : P.dV ({R.r,R.s} ×ˢ univ) = 0 :=
      P.dV_null (toFinite _).measurableSet ((toFinite _).measure_zero _)
    filter_upwards [ae_restrict_mem R.closed.1.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₂)] with p hp hp'
    exact R.slab_divergence ⟨hp.1.1.lt_of_ne fun h => hp' ⟨.inl h.symm,mem_univ _⟩,
      hp.1.2.lt_of_ne fun h => hp' ⟨.inr h,mem_univ _⟩⟩
  obtain ⟨-,-,-,h₂,h₃⟩ := R.current_identity (SmoothVector.mono
    (I := Time.Domain.closedInterval R.lt) (J := Time.Domain.closedInterval P.pos)
      R.interval_subset hJ) hK h₀
  rw [integral_congr_ae h₁] at h₃
  exact ⟨h₂.congr h₁,h₃⟩

end Region

end Curvature.ProductSlab.NormalProduct
