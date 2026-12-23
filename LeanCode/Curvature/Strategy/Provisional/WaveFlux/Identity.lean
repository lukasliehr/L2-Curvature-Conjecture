import Curvature.Strategy.Provisional.WaveFlux.Balance

/-!
# The energy identity on a fixed signed region, conclusion

Lemma `st:fd152-2:wave-flux`. The regional identity of the normal product for the energy current is
written on the labelled strip. It holds for every real level, the empty one included, and gives
the energy balance of every face over its own closed strip.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Atoms (Test bulk differentialSupport stress)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.PhaseSlab (sliceVolume)
open ProductSlab (Window)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ)
    {W : Window S} (σ : Sign) (θ : Sphere) (a : ℝ) {f : W.J × Space → ℝ}

namespace WaveFlux

/-- The region of the normal product over the window. -/
def opticalRegion (W : Window S) : (I.normalProduct hc).Region :=
  (I.optical hc σ θ).region a (window_bounds W).1 W.lt (window_bounds W).2

variable {I σ θ a}

theorem region_mem (q : W.J × Space) :
    q ∈ region I W σ θ a ↔ (I.optical hc σ θ).w (incl q) ≤ a := by
  rw [I.optical_labels hc]
  rfl

theorem cap_set (r : W.J) : slice r ⁻¹' region I W σ θ a =
    (opticalRegion I hc σ θ a W).cap r.val := Set.ext fun x => region_mem hc (r,x)

theorem domain_set : incl ⁻¹' (opticalRegion I hc σ θ a W).domain = region I W σ θ a :=
  Set.ext fun q => ⟨fun h => (region_mem hc q).mpr h.2,
    fun h => ⟨q.1.property,(region_mem hc q).mp h⟩⟩

variable (I σ θ a)

include hc in
/-- The energy identity on the region `{-v_σ ≤ a}` of the strip for real integrals. The cap, face
and bulk integrals converge. -/
theorem real_identity (hf : Test A f) :
    (∀ r ∈ ({first W,last W} : Set W.J), IntegrableOn (fun x => stress (g := I.labelled.metric W) f
      (r,x) ((I.labelled.setting W).e 0 (r,x)) ((I.labelled.setting W).e 0 (r,x)))
        (slice r ⁻¹' region I W σ θ a) (I.labelled.μ (I.labelled.time W r))) ∧
    Integrable (fluxDensity I.labelled W σ θ f) (I.labelled.level W σ θ a) ∧
    IntegrableOn (bulk (I.labelled.setting W) f) (region I W σ θ a) (I.labelled.vol W) ∧
    I.labelled.cap W (region I W σ θ a) f (last W) +
        ∫ q, (1/2) * fluxDensity I.labelled W σ θ f q ∂I.labelled.level W σ θ a =
      I.labelled.cap W (region I W σ θ a) f (first W) -
        I.labelled.source W (region I W σ θ a) f := by
  let R := opticalRegion I hc σ θ a W
  let Q := I.optical hc σ θ
  let J : Event → Event := currentField I.toGeometry W f
  have he : MeasurableEmbedding (incl : W.J × Space → Event) := incl_measurableEmbedding W.J
  have h₀ : ∀ y ∈ R.strip, y ∉ incl '' differentialSupport A f → J y = 0 := fun y hy hn => by
    let q : W.J × Space := (⟨y.1,hy.1⟩,y.2)
    exact currentField_zero (G := I.toGeometry) (q := q) fun hq => hn ⟨q,hq,rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := R.current_identity (J := J) (currentField_smooth hf.smooth)
    (hf.compact.image incl_continuous) h₀
  have hc₁ (r : W.J) : (fun x => stress (g := I.labelled.metric W) f (r,x)
      ((I.labelled.setting W).e 0 (r,x)) ((I.labelled.setting W).e 0 (r,x))) =
        fun x => -(I.normalProduct hc).slab.metric (r.val,x) (J (r.val,x))
          ((I.normalProduct hc).slab.T (r.val,x)) :=
    funext fun x => (cap_labels I hc (f := f) (r,x)).symm
  have hc₂ (r : W.J) : I.labelled.cap W (region I W σ θ a) f r =
      ∫ x in R.cap r.val, -(I.normalProduct hc).slab.metric (r.val,x) (J (r.val,x))
        ((I.normalProduct hc).slab.T (r.val,x)) ∂sliceVolume (I.normalProduct hc).slab r.val := by
    rw [ProductSlab.Framed.cap,hc₁,cap_set hc r,volume_labels]
    rfl
  have hl : (fun y => -(I.normalProduct hc).slab.metric y (J y) (R.generator y)) ∘
      (incl : W.J × Space → Event) = fun q => (1/2) * fluxDensity I.labelled W σ θ f q :=
    funext fun q => lateral_labels I hc σ θ (f := f) q
  have hm : R.faceMeasure = (I.labelled.level W σ θ a).map incl := (level_map I hc W σ θ a).symm
  have hd : (R.slab.currentDivergence J) ∘ (incl : W.J × Space → Event) =
      fun q => -bulk (I.labelled.setting W) f q :=
    funext fun q => subslab_divergence (G := I.toGeometry) hf.smooth R.interval_subset q
  have hv : (I.normalProduct hc).dV.restrict R.domain =
      ((I.labelled.vol W).map incl).restrict R.domain := by
    have h : R.domain ∩ Icc W.a W.b ×ˢ univ = R.domain :=
      inter_eq_left.mpr fun y hy => ⟨hy.1,mem_univ _⟩
    rw [vol_map I hc W,Measure.restrict_restrict R.closed.1.measurableSet,h]
  have hi : IntegrableOn (fun q => -bulk (I.labelled.setting W) f q) (region I W σ θ a)
      (I.labelled.vol W) := by
    have h := h₄
    rw [IntegrableOn,hv] at h
    have h' := he.integrableOn_map_iff.mp h
    rwa [hd,domain_set hc] at h'
  have hg : Integrable (fun q => (1/2) * fluxDensity I.labelled W σ θ f q)
      (I.labelled.level W σ θ a) := by
    rw [hm,he.integrable_map_iff,hl] at h₃
    exact h₃
  refine ⟨?_,?_,?_,?_⟩
  · rintro r (rfl | rfl)
    · rw [hc₁,cap_set hc,volume_labels]
      exact h₂
    · rw [hc₁,cap_set hc,volume_labels]
      exact h₁
  · have h := hg.const_mul 2
    refine h.congr (.of_forall fun q => ?_)
    change 2 * ((1/2) * fluxDensity I.labelled W σ θ f q) = _
    ring
  · exact (hi.neg).congr (.of_forall fun q => neg_neg _)
  · have hs : ∫ y in R.domain, R.slab.currentDivergence J y ∂(I.normalProduct hc).dV =
        -I.labelled.source W (region I W σ θ a) f := by
      rw [hv,he.setIntegral_map,domain_set hc,ProductSlab.Framed.source,← integral_neg]
      exact integral_congr_ae (.of_forall fun q => congrFun hd q)
    have hk : ∫ y, -(I.normalProduct hc).slab.metric y (J y) (R.generator y) ∂R.faceMeasure =
        ∫ q, (1/2) * fluxDensity I.labelled W σ θ f q ∂I.labelled.level W σ θ a := by
      rw [hm,he.integral_map]
      exact integral_congr_ae (.of_forall fun q => congrFun hl q)
    rw [hs,hk] at h₅
    rw [hc₂,hc₂,sub_eq_add_neg]
    exact h₅

variable (W) in
/-- The flux `½∫((Lf)² + |∇_Pf|²) n dt dA_t` through the level `-v_σ = a` of the strip. It is zero
for an empty level. -/
def flux (f : W.J × Space → ℝ) : ℝ≥0∞ :=
  (1/2) * ∫⁻ q, ENNReal.ofReal (fluxDensity I.labelled W σ θ f q) ∂I.labelled.level W σ θ a

include hc in
theorem flux_eq (hf : Test A f) : flux I W σ θ a f =
    ENNReal.ofReal (∫ q, (1/2) * fluxDensity I.labelled W σ θ f q
      ∂I.labelled.level W σ θ a) := by
  have hi := (real_identity I hc σ θ a hf).2.1.const_mul (1/2)
  rw [flux,ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun q =>
    mul_nonneg (by norm_num) (fluxDensity_nonneg I.labelled W σ θ f q)),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun q => ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [one_div,one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

include hc in
/-- The identity (H0) in the extended reals. -/
theorem extended_identity (hf : Test A f) :
    (I.labelled.cap W (region I W σ θ a) f (last W) : EReal) + (flux I W σ θ a f : EReal) =
      ((I.labelled.cap W (region I W σ θ a) f (first W) -
        I.labelled.source W (region I W σ θ a) f : ℝ) : EReal) := by
  have h₀ : 0 ≤ ∫ q, (1/2) * fluxDensity I.labelled W σ θ f q ∂I.labelled.level W σ θ a :=
    integral_nonneg fun q =>
      mul_nonneg (by norm_num) (fluxDensity_nonneg I.labelled W σ θ f q)
  rw [flux_eq I hc σ θ a hf,EReal.coe_ennreal_ofReal,max_eq_left h₀,← EReal.coe_add,
    (real_identity I hc σ θ a hf).2.2.2]

end WaveFlux
end Curvature.Strategy.Provisional
