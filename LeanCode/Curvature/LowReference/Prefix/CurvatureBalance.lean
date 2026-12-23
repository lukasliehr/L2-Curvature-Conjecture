import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.ProductSlab.Atoms.LeafSobolev
import Curvature.ProductSlab.Regions.Currents
import Curvature.ProductSlab.Regions.Null

/-!
# The balance of a current with finite energy

For `st:fd180-2:curvature`. On a region of a normal product over `ℝ³` let `J` be a smooth current
with nonnegative densities on the caps and on the lateral face. If the length of its spatial part is
at most a multiple of its energy density `-𝐠(J,T)`, and this density is integrable on the region,
then the flux through the upper cap and through the face is at most the flux through the lower cap
and the integral of `|div J|`. The cutoffs `χ_L` of the space have `|dχ_L| ≤ C/(L+1)`, and
Fatou's lemma gives the limit.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct.Region

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (sliceVolume smooth_continuousOn)

section Compact

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M} (R : P.Region) {J : ℝ × M → ℝ × E}
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The flux density of a current with compact support is integrable on the face. -/
theorem face_integrable (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J)
    {K : Set (ℝ × M)} (hK : IsCompact K) (h₀ : ∀ p ∈ R.strip, p ∉ K → J p = 0) :
    Integrable (fun p => -P.slab.metric p (J p) (R.generator p)) R.faceMeasure :=
  (R.current_identity (SmoothVector.mono (I := Time.Domain.closedInterval R.lt)
    (J := Time.Domain.closedInterval P.pos) R.interval_subset hJ) hK h₀).2.2.1

/-- The balance of a current with compact support, as an inequality of extended integrals. -/
theorem compact_balance (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J)
    {K : Set (ℝ × M)} (hK : IsCompact K) (h₀ : ∀ p ∈ R.strip, p ∉ K → J p = 0)
    (h₁ : ∀ x, 0 ≤ -P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x)))
    (h₂ : ∀ᵐ p ∂R.faceMeasure, 0 ≤ -P.slab.metric p (J p) (R.generator p)) :
    (∫⁻ x in R.cap R.s, ENNReal.ofReal (-P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x)))
        ∂sliceVolume P.slab R.s) +
      ∫⁻ p, ENNReal.ofReal (-P.slab.metric p (J p) (R.generator p)) ∂R.faceMeasure ≤
    (∫⁻ x in R.cap R.r, ‖P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x))‖ₑ
        ∂sliceVolume P.slab R.r) +
      ∫⁻ p in R.domain, ‖P.slab.currentDivergence J p‖ₑ ∂P.dV := by
  obtain ⟨hs,-,hf,-,-⟩ := R.current_identity (SmoothVector.mono
    (I := Time.Domain.closedInterval R.lt) (J := Time.Domain.closedInterval P.pos)
      R.interval_subset hJ) hK h₀
  obtain ⟨-,he⟩ := R.current_identity_product hJ hK h₀
  rw [← ofReal_integral_eq_lintegral_ofReal hs (.of_forall h₁),
    ← ofReal_integral_eq_lintegral_ofReal hf h₂,
    ← ENNReal.ofReal_add (integral_nonneg h₁) (integral_nonneg_of_ae h₂),he]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans_eq ?_)
    exact lintegral_congr fun x => enorm_neg _
  · exact (Real.ofReal_le_enorm _).trans (enorm_integral_le_lintegral_enorm _)

end Compact

section Limit

/-- Fatou's lemma for a sum of two terms with a convergent majorant. -/
private theorem add_le_limit {u v w : ℕ → ℝ≥0∞} {a b c : ℝ≥0∞} (ha : a ≤ liminf u atTop)
    (hb : b ≤ liminf v atTop) (h : ∀ L, u L + v L ≤ w L) (hw : Tendsto w atTop (𝓝 c)) :
    a + b ≤ c := by
  have hm (f : ℕ → ℝ≥0∞) : Monotone fun n => ⨅ i, ⨅ (_ : n ≤ i), f i := fun m n hmn =>
    le_iInf₂ fun i hi => iInf₂_le i (hmn.trans hi)
  refine (add_le_add ha hb).trans (le_trans ?_ ((liminf_le_liminf (.of_forall h)).trans_eq
    hw.liminf_eq))
  rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat,
    ENNReal.iSup_add_iSup_of_monotone (hm u) (hm v)]
  exact iSup_mono fun n => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

/-- Fatou's lemma for cutoffs that are eventually one at each point. -/
private theorem fatou_cutoff {α : Type*} [MeasurableSpace α] {μ : Measure α} {θ : ℕ → α → ℝ}
    {f : α → ℝ} (h : ∀ x, ∀ᶠ L in atTop, θ L x = 1)
    (hm : ∀ L, AEMeasurable (fun x => ENNReal.ofReal (θ L x * f x)) μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      liminf (fun L => ∫⁻ x, ENNReal.ofReal (θ L x * f x) ∂μ) atTop := by
  refine (lintegral_congr fun x => ?_).trans_le (lintegral_liminf_le' hm)
  refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [h x] with L hL
  rw [hL,one_mul]

variable {P : NormalProduct Space Space} (R : P.Region) {J : ℝ × Space → ℝ × Space}

omit R in
/-- The differential of a function of the space along a vector. -/
theorem _root_.Curvature.ProductSlab.NormalProduct.space_diff {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {p : ℝ × Space} (hp : p ∈ P.carrier) (X : ℝ × Space) :
    diff (E := Space) (Time.Domain.closedInterval P.pos) (fun q : ℝ × Space => χ q.2) p X =
      fderiv ℝ χ p.2 X.2 := by
  have hu : UniqueDiffWithinAt ℝ (Optical.Slab.side (Icc 0 P.S) Space) p :=
    ((uniqueDiffOn_Icc P.pos).prod uniqueDiffOn_univ) p hp
  have h := ((hχ.differentiable (by simp) p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Space))).hasFDerivWithinAt
      (s := Optical.Slab.side (Icc 0 P.S) Space)
  rw [Optical.Buffer.diff_space]
  exact congrArg (fun L : ℝ × Space →L[ℝ] ℝ => L X) (h.fderivWithin hu)

/-- The energy density `-𝐠(J,T)` is continuous on the slab. -/
theorem _root_.Curvature.ProductSlab.NormalProduct.energy_continuousOn
    (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J) :
    ContinuousOn (fun p => -P.slab.metric p (J p) (P.slab.T p)) P.carrier :=
  (P.lapse_continuousOn.mul (smooth_continuousOn hJ.time)).congr fun p hp => P.time_flux hp (J p)

section Cutoff

variable {χ : Space → ℝ} {a c : ℝ}

omit R in
/-- The divergence of a current multiplied by a cutoff of the space. -/
theorem cutoff_divergence (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J)
    (hχ : ContDiff ℝ ∞ χ) (h₀ : ∀ x, χ x ∈ Icc (0:ℝ) 1) (ha : ∀ x, ‖fderiv ℝ χ x‖ ≤ a)
    {p : ℝ × Space} (hp : p ∈ P.carrier)
    (h₁ : 0 ≤ -P.slab.metric p (J p) (P.slab.T p))
    (h₂ : ‖(J p).2‖ ≤ c * -P.slab.metric p (J p) (P.slab.T p)) :
    ‖P.slab.currentDivergence (fun p => χ p.2 • J p) p‖ₑ ≤ ‖P.slab.currentDivergence J p‖ₑ +
      ENNReal.ofReal (a*|c|) * ENNReal.ofReal (-P.slab.metric p (J p) (P.slab.T p)) := by
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hac : 0 ≤ a*|c| := mul_nonneg ha₀ (abs_nonneg c)
  have h : P.slab.currentDivergence (fun p => χ p.2 • J p) p =
      χ p.2 * P.slab.currentDivergence J p + fderiv ℝ χ p.2 (J p).2 :=
    (P.slab.divergence_smul (f := fun p => χ p.2) (smooth_of_space hχ.contMDiff) hJ hp.1).trans
      (congrArg (_ + ·) (space_diff hχ hp (J p)))
  rw [h,← ENNReal.ofReal_mul hac,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hac h₁)]
  refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_mul,Real.norm_of_nonneg (h₀ p.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₀ p.2).2
  · exact (((fderiv ℝ χ p.2).le_opNorm _).trans (mul_le_mul (ha p.2)
      (h₂.trans (mul_le_mul_of_nonneg_right (le_abs_self c) h₁)) (norm_nonneg _) ha₀)).trans_eq
        (mul_assoc _ _ _).symm

variable (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J) (hχ : ContDiff ℝ ∞ χ)
  (hχc : HasCompactSupport χ)
include hJ hχ hχc

/-- A current multiplied by a cutoff of the space is smooth with compact support on the strip. -/
theorem cutoff_compact : SmoothVector (Time.Domain.closedInterval P.pos)
      (fun p : ℝ × Space => χ p.2 • J p) ∧ IsCompact (Icc R.r R.s ×ˢ tsupport χ) ∧
    ∀ p ∈ R.strip, p ∉ Icc R.r R.s ×ˢ tsupport χ → χ p.2 • J p = 0 :=
  ⟨SmoothVector.smul (f := fun p : ℝ × Space => χ p.2) (smooth_of_space hχ.contMDiff) hJ,
    isCompact_Icc.prod hχc,fun p hp hn => by
      rw [image_eq_zero_of_notMem_tsupport fun hx => hn ⟨hp.1,hx⟩,zero_smul]⟩

omit hJ hχ hχc R in
theorem cutoff_pair (p V : ℝ × Space) : -P.slab.metric p (χ p.2 • J p) V =
    χ p.2 * -P.slab.metric p (J p) V := by
  rw [map_smul,smul_apply,smul_eq_mul,mul_neg]

theorem cutoff_measurable : AEMeasurable
    (fun p => ENNReal.ofReal (χ p.2 * -P.slab.metric p (J p) (R.generator p))) R.faceMeasure := by
  obtain ⟨h₁,h₂,h₃⟩ := R.cutoff_compact hJ hχ hχc
  have h := R.face_integrable h₁ h₂ h₃
  simp only [cutoff_pair] at h
  exact h.aestronglyMeasurable.aemeasurable.ennreal_ofReal

/-- The balance for one cutoff of the space. -/
theorem cutoff_balance (h₀ : ∀ x, χ x ∈ Icc (0:ℝ) 1) (ha : ∀ x, ‖fderiv ℝ χ x‖ ≤ a)
    (h₁ : ∀ p ∈ P.carrier, 0 ≤ -P.slab.metric p (J p) (P.slab.T p))
    (h₂ : ∀ p ∈ P.carrier, ‖(J p).2‖ ≤ c * -P.slab.metric p (J p) (P.slab.T p))
    (h₃ : ∀ᵐ p ∂R.faceMeasure, 0 ≤ -P.slab.metric p (J p) (R.generator p)) :
    (∫⁻ x in R.cap R.s, ENNReal.ofReal
        (χ x * -P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x))) ∂sliceVolume P.slab R.s) +
      ∫⁻ p, ENNReal.ofReal (χ p.2 * -P.slab.metric p (J p) (R.generator p)) ∂R.faceMeasure ≤
    (∫⁻ x in R.cap R.r, ENNReal.ofReal (-P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x)))
        ∂sliceVolume P.slab R.r) +
      ((∫⁻ p in R.domain, ‖P.slab.currentDivergence J p‖ₑ ∂P.dV) + ENNReal.ofReal (a*|c|) *
        ∫⁻ p in R.domain, ENNReal.ofReal (-P.slab.metric p (J p) (P.slab.T p)) ∂P.dV) := by
  have hs : R.s ∈ Icc 0 P.S := R.interval_subset (right_mem_Icc.mpr R.lt.le)
  have hr : R.r ∈ Icc 0 P.S := R.interval_subset (left_mem_Icc.mpr R.lt.le)
  have hD : R.domain ⊆ P.carrier := fun p hp => ⟨R.interval_subset hp.1,mem_univ _⟩
  have hDm : MeasurableSet R.domain := R.closed.1.measurableSet
  obtain ⟨hY,hK,hK₀⟩ := R.cutoff_compact hJ hχ hχc
  have h := R.compact_balance hY hK hK₀
    (fun x => by
      rw [cutoff_pair (p := (R.s,x))]
      exact mul_nonneg (h₀ x).1 (h₁ _ ⟨hs,mem_univ _⟩))
    (h₃.mono fun p hp => by
      rw [cutoff_pair]
      exact mul_nonneg (h₀ p.2).1 hp)
  simp only [cutoff_pair] at h
  refine h.trans (add_le_add (lintegral_mono fun x => ?_) ?_)
  · have hx : (R.r,x) ∈ P.carrier := ⟨hr,mem_univ _⟩
    have he : ‖P.slab.metric (R.r,x) (χ x • J (R.r,x)) (P.slab.T (R.r,x))‖ₑ =
        ENNReal.ofReal (χ x * -P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x))) := by
      rw [← enorm_neg,cutoff_pair (p := (R.r,x))]
      exact Real.enorm_of_nonneg (mul_nonneg (h₀ x).1 (h₁ _ hx))
    exact he.trans_le (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (h₁ _ hx) (h₀ x).2))
  · have hqm : AEMeasurable (fun p => ENNReal.ofReal
        (-P.slab.metric p (J p) (P.slab.T p))) (P.dV.restrict R.domain) :=
      (((energy_continuousOn hJ).mono hD).aemeasurable hDm).ennreal_ofReal
    refine (setLIntegral_mono' hDm fun p hp => cutoff_divergence hJ hχ h₀ ha (hD hp)
      (h₁ p (hD hp)) (h₂ p (hD hp))).trans_eq ?_
    rw [lintegral_add_right' _ (hqm.const_mul _),lintegral_const_mul'' _ hqm]

end Cutoff

/-- **The balance of a current with finite energy.** The spatial part of the current is bounded by
its energy density, which is integrable on the region. -/
theorem balance (hJ : SmoothVector (Time.Domain.closedInterval P.pos) J) {c : ℝ}
    (h₁ : ∀ p ∈ P.carrier, 0 ≤ -P.slab.metric p (J p) (P.slab.T p))
    (h₂ : ∀ p ∈ P.carrier, ‖(J p).2‖ ≤ c * -P.slab.metric p (J p) (P.slab.T p))
    (h₃ : ∀ᵐ p ∂R.faceMeasure, 0 ≤ -P.slab.metric p (J p) (R.generator p))
    (hq : ∫⁻ p in R.domain, ENNReal.ofReal (-P.slab.metric p (J p) (P.slab.T p)) ∂P.dV ≠ ⊤) :
    (∫⁻ x in R.cap R.s, ENNReal.ofReal (-P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x)))
        ∂sliceVolume P.slab R.s) +
      ∫⁻ p, ENNReal.ofReal (-P.slab.metric p (J p) (R.generator p)) ∂R.faceMeasure ≤
    (∫⁻ x in R.cap R.r, ENNReal.ofReal (-P.slab.metric (R.r,x) (J (R.r,x)) (P.slab.T (R.r,x)))
        ∂sliceVolume P.slab R.r) +
      ∫⁻ p in R.domain, ‖P.slab.currentDivergence J p‖ₑ ∂P.dV := by
  obtain ⟨χ,C,hC,hχ,hχ',hχ₁⟩ := FixedPhase.exists_cutoffs
  have hs : R.s ∈ Icc 0 P.S := R.interval_subset (right_mem_Icc.mpr R.lt.le)
  have h₀ : Tendsto (fun L : ℕ => C/(L+1)*|c|) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C*|c|)
    rw [mul_zero] at h
    exact h.congr fun L => by ring
  have hlim := ((ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).comp h₀)
    (b := ∫⁻ p in R.domain, ENNReal.ofReal (-P.slab.metric p (J p) (P.slab.T p)) ∂P.dV)
      (Or.inr hq)).const_add
        (∫⁻ p in R.domain, ‖P.slab.currentDivergence J p‖ₑ ∂P.dV)).const_add
          (∫⁻ x in R.cap R.r, ENNReal.ofReal (-P.slab.metric (R.r,x) (J (R.r,x))
            (P.slab.T (R.r,x))) ∂sliceVolume P.slab R.r)
  rw [ENNReal.ofReal_zero,zero_mul,add_zero] at hlim
  have h₄ := fatou_cutoff (μ := (sliceVolume P.slab R.s).restrict (R.cap R.s)) (θ := χ)
    (f := fun x => -P.slab.metric (R.s,x) (J (R.s,x)) (P.slab.T (R.s,x))) hχ₁ fun L =>
      ((hχ L).1.continuous.mul ((energy_continuousOn hJ).comp_continuous
        (Continuous.prodMk_right R.s) fun x =>
          ⟨hs,mem_univ _⟩)).measurable.ennreal_ofReal.aemeasurable
  have h₅ := fatou_cutoff (μ := R.faceMeasure) (θ := fun L (p : ℝ × Space) => χ L p.2)
    (f := fun p => -P.slab.metric p (J p) (R.generator p)) (fun p => hχ₁ p.2)
      fun L => R.cutoff_measurable hJ (hχ L).1 (hχ L).2.1
  exact add_le_limit h₄ h₅ (fun L => R.cutoff_balance hJ (hχ L).1 (hχ L).2.1 (hχ L).2.2
    (hχ' L) h₁ h₂ h₃) hlim

end Limit

end Curvature.ProductSlab.NormalProduct.Region
