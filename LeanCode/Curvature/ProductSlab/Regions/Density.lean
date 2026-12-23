import Curvature.ProductSlab.Regions.Charts

/-!
# The density of the face measure in adapted coordinates

The last claims of `st:fm158-1:region-data`. In coordinates `(t,z = w,y)` the face measure of the
level `{w = c}` is `n √det(g_AB) dt dy` at `z = c`, over the open time interval. The density is
continuous up to the caps, since the coordinates are smooth there. Hence the face measure is finite
on a neighbourhood of every point of the product, so it is finite on compact sets.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (lapseExt lapseExt_measurable smooth_continuousOn space)
open Optical.Slab (SmoothParam side)
open Coarea.RegularLevel (sideMatrix)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M}

namespace OpticalFunction.LevelChart

variable {Q : P.OpticalFunction} (X : Q.LevelChart)

/-- The part of the range of the coordinates over the time interval of the product. -/
def range : Set (ℝ × ℝ × R₂) := Icc 0 P.S ×ˢ univ ∩ X.target

/-- The point with the coordinates `(t,z,y)`. -/
def point (q : ℝ × ℝ × R₂) : ℝ × M := (q.1,(X.chart q.1).symm (X.split.symm q.2))

/-- The spatial metric `(g_AB)` on the directions of y. -/
def sideMetric (q : ℝ × ℝ × R₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  sideMatrix (P.slab.h q.1) (X.chart q.1) X.split (EuclideanSpace.basisFun (Fin 2) ℝ) q.2

/-- The density `n √det(g_AB)`. -/
def density (q : ℝ × ℝ × R₂) : ℝ := P.slab.n (X.point q) * √(X.sideMetric q).det

theorem range_measurable : MeasurableSet X.range :=
  (measurableSet_Icc.prod .univ).inter X.target_open.measurableSet

variable {X} in
theorem point_mem {q : ℝ × ℝ × R₂} (hq : q ∈ X.range) :
    X.point q ∈ P.carrier ∩ X.source := by
  have h := (X.chart q.1).map_target ((X.mem_target q.1 hq.1.1 q.2).mp hq.2)
  exact ⟨⟨hq.1.1,mem_univ _⟩,(X.mem_source q.1 hq.1.1 _).mpr h⟩

theorem point_continuousOn : ContinuousOn X.point X.range :=
  continuous_fst.continuousOn.prodMk X.inverse.continuousOn

/-- The metric on the directions of y is continuous up to the caps. -/
theorem sideMetric_continuousOn : ContinuousOn X.sideMetric X.range := by
  intro q₀ hq₀
  let x₀ : M := (X.point q₀).2
  let χ := chartAt E x₀
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ χ.source := mem_chart_source E x₀
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp X.inverse.continuousOn χ.source χ.open_source
  let A : Set (ℝ × ℝ × R₂) := Icc 0 P.S ×ˢ univ ∩ (X.target ∩ O)
  have hA : UniqueDiffOn ℝ A := ((uniqueDiffOn_Icc P.pos).prod uniqueDiffOn_univ).inter
    (X.target_open.inter hO)
  have hr {q : ℝ × ℝ × R₂} (hq : q ∈ A) : q ∈ X.range := ⟨hq.1,hq.2.1⟩
  have hs {q : ℝ × ℝ × R₂} (hq : q ∈ A) : (X.point q).2 ∈ χ.source :=
    (he.symm.subset ⟨hq.2.2,hr hq⟩ : q ∈ _ ∩ _).1
  have hq₀' : q₀ ∈ A := ⟨hq₀.1,hq₀.2,(he.subset ⟨hx₀,hq₀⟩ : q₀ ∈ O ∩ _).1⟩
  let Φ : ℝ × ℝ × R₂ → E := fun q => χ (X.point q).2
  have hΦ : ContDiffOn ℝ ∞ Φ A := ((contMDiffOn_of_mem_maximalAtlas hχ).comp
    (X.inverse.mono fun q hq => hr hq) fun q hq => hs hq).contDiffOn
  let D : ℝ × ℝ × R₂ → (ℝ × ℝ × R₂ →L[ℝ] E) := fderivWithin ℝ Φ A
  have hD : ContinuousOn D A := hΦ.continuousOn_fderivWithin hA (by simp)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc (i k : Fin 2) {q : ℝ × ℝ × R₂} (hq : q ∈ A) : X.sideMetric q i k =
      P.slab.spatialIn χ (q.1,Φ q) (D q (0,0,b i)) (D q (0,0,b k)) := by
    obtain ⟨t,v⟩ := q
    have ht : t ∈ Icc 0 P.S := hq.1.1
    have hv : X.split.symm v ∈ (X.chart t).target := (X.mem_target t ht v).mp hq.2.1
    have h₁ : HasFDerivAt (fun a : E => Φ (t,X.split a))
        ((D (t,v)).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × R₂)).comp
          (X.split : E →L[ℝ] ℝ × R₂))) (X.split.symm v) := by
      have h₂ : HasFDerivWithinAt Φ (D (t,v)) A (t,X.split (X.split.symm v)) := by
        rw [X.split.apply_symm_apply]
        exact ((hΦ _ hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have h₃ : HasFDerivAt (fun a : E => (t,X.split a))
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × R₂)).comp (X.split : E →L[ℝ] ℝ × R₂))
          (X.split.symm v) :=
        (hasFDerivAt_prodMk_right t _).comp _ X.split.hasFDerivAt
      refine h₂.comp_hasFDerivAt (f := fun a : E => (t,X.split a)) (X.split.symm v) h₃ ?_
      have h₄ : (fun a : E => (t,X.split a)) ⁻¹' (X.target ∩ O) ∈ 𝓝 (X.split.symm v) :=
        h₃.continuousAt.preimage_mem_nhds ((X.target_open.inter hO).mem_nhds (by
          rw [X.split.apply_symm_apply]
          exact hq.2))
      filter_upwards [h₄] with a ha
      exact ⟨⟨ht,mem_univ _⟩,ha⟩
    have h₅ : (fun a : E => Φ (t,X.split a)) = χ ∘ (X.chart t).symm := funext fun a => by
      change χ ((X.chart t).symm (X.split.symm (X.split a))) = _
      rw [X.split.symm_apply_apply]
      rfl
    rw [h₅] at h₁
    have h₆ := Atlas.coefficients_transition (X.atlas t ht) ((X.chart t).map_target hv) hχ
      (hs hq) (P.slab.h t) (X.split.symm (0,b i)) (X.split.symm (0,b k))
    rw [(X.chart t).right_inv hv,h₁.fderiv] at h₆
    refine h₆.trans ?_
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.inr_apply]
    rfl
  have hn : A ∈ 𝓝[X.range] q₀ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hO.mem_nhds hq₀'.2.2)] with q h₁ h₂
    exact ⟨h₁.1,h₁.2,h₂⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hn
  have h₀ := (P.slab.smooth_spatialIn (z := (q₀.1,Φ q₀)) ⟨hq₀.1.1,χ.map_source hx₀⟩
    hχ).continuousWithinAt
  have h₁ : ContinuousWithinAt (fun q => P.slab.spatialIn χ (q.1,Φ q)) A q₀ :=
    h₀.comp (f := fun q : ℝ × ℝ × R₂ => (q.1,Φ q)) (x := q₀)
      (continuous_fst.continuousWithinAt.prodMk (hΦ.continuousOn q₀ hq₀'))
      fun q hq => ⟨hq.1.1,mem_univ _⟩
  refine continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun k => ?_
  refine ContinuousWithinAt.congr ?_ (fun q hq => hc i k hq) (hc i k hq₀')
  exact (h₁.clm_apply ((hD q₀ hq₀').clm_apply continuousWithinAt_const)).clm_apply
    ((hD q₀ hq₀').clm_apply continuousWithinAt_const)

theorem density_continuousOn : ContinuousOn X.density X.range := by
  have h₁ : ContinuousOn (fun q => P.slab.n (X.point q)) X.range :=
    P.lapse_continuousOn.comp X.point_continuousOn fun q hq => (point_mem hq).1
  exact h₁.mul ((Continuous.matrix_det continuous_id).comp_continuousOn
    X.sideMetric_continuousOn).sqrt

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] {c r s : ℝ}

/-- The parameters `(t,y)` of the face `{w = c}` over the open time interval. -/
def parameters (c r s : ℝ) : Set (ℝ × R₂) := {a | a.1 ∈ Ioo r s ∧ (a.1,c,a.2) ∈ X.target}

/-- In adapted coordinates the face measure is `n √det(g_AB) dt dy` at `z = c`. -/
theorem lintegral_faceMeasure (hr : 0 ≤ r) (hs : s ≤ P.S) {f : ℝ × M → ℝ≥0∞} (hf : Measurable f)
    (hX : Function.support f ⊆ X.source) :
    ∫⁻ p, f p ∂Q.faceMeasure c r s = ∫⁻ a in X.parameters c r s,
      f (X.point (a.1,c,a.2)) * ENNReal.ofReal (X.density (a.1,c,a.2)) := by
  have hI : Ioo r s ⊆ Icc 0 P.S := Ioo_subset_Icc_self.trans (Icc_subset_Icc hr hs)
  let ι : ℝ × R₂ → ℝ × ℝ × R₂ := fun a => (a.1,c,a.2)
  have hι : Continuous ι := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  let A := X.parameters c r s
  have hA : MeasurableSet A :=
    (measurableSet_Ioo.preimage measurable_fst).inter (X.target_open.preimage hι).measurableSet
  have hm : MapsTo ι A X.range := fun a ha => ⟨⟨hI ha.1,mem_univ _⟩,ha.2⟩
  let F : ℝ × R₂ → ℝ≥0∞ := fun a => f (X.point (ι a)) * ENNReal.ofReal (X.density (ι a))
  have hF : AEMeasurable F (volume.restrict A) :=
    (hf.comp_aemeasurable ((X.point_continuousOn.comp hι.continuousOn hm).aemeasurable hA)).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((X.density_continuousOn.comp hι.continuousOn hm).aemeasurable hA))
  have hF' : AEMeasurable (A.indicator F) := (aemeasurable_indicator_iff hA).mpr hF
  refine (Q.lintegral_faceMeasure hr hs hf).trans ?_
  change _ = ∫⁻ a in A, F a
  rw [← lintegral_indicator hA,Measure.volume_eq_prod,lintegral_prod _ hF',
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo r s
  · have ht' := hI ht
    rw [indicator_of_mem ht]
    let G : M → ℝ≥0∞ := fun x => f (t,x) * lapseExt P.slab (t,x)
    have hG : Measurable G := (hf.comp measurable_prodMk_left).mul
      ((lapseExt_measurable _).comp measurable_prodMk_left)
    have hn (x : M) : lapseExt P.slab (t,x) = ENNReal.ofReal (P.slab.n (t,x)) := by
      rw [lapseExt,indicator_of_mem (show (t,x) ∈ space _ M from ⟨ht',mem_univ _⟩)]
    have hs' : Function.support G ⊆ (X.chart t).source := fun x hx =>
      (X.mem_source t ht' x).mp (hX fun h0 => hx (by
        change f (t,x) * _ = 0
        rw [h0,zero_mul]))
    let e : R₂ ≃ₗᵢ[ℝ] Coarea.RegularLevel.Free E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (by rw [P.slab.dimension]))
    let B : Set R₂ := {y | X.split.symm (c,y) ∈ (X.chart t).target}
    have hB : MeasurableSet B := ((X.chart t).open_target.preimage
      (X.split.symm.continuous.comp (Continuous.prodMk_right c))).measurableSet
    calc ∫⁻ x, f (t,x) * ENNReal.ofReal (P.slab.n (t,x)) ∂Q.sectionArea c t
        = ∫⁻ x, G x ∂Q.sectionArea c t := lintegral_congr fun x => by rw [← hn]
      _ = ∫⁻ y in B, G ((X.chart t).symm (X.split.symm (c,y))) *
            ENNReal.ofReal √(X.sideMetric (t,c,y)).det :=
          (Q.lintegral_sectionArea ht' hG).trans ((Q.regular.level ht').lintegral_area_chart e
            X.split (X.atlas t ht') (subset_univ _) (X.level t ht')
            (EuclideanSpace.basisFun (Fin 2) ℝ) hG hs' c)
      _ = ∫⁻ y, A.indicator F (t,y) := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ B
        · have hy' : (t,y) ∈ A := ⟨ht,(X.mem_target t ht' (c,y)).mpr hy⟩
          have hp : 0 ≤ P.slab.n (X.point (ι (t,y))) := (P.slab.positive t ht' _).le
          rw [indicator_of_mem hy,indicator_of_mem hy']
          change f _ * lapseExt P.slab _ * _ = f _ * ENNReal.ofReal (P.slab.n _ * _)
          rw [hn,ENNReal.ofReal_mul hp,← mul_assoc]
          rfl
        · have hy' : (t,y) ∉ A := fun h => hy ((X.mem_target t ht' (c,y)).mp h.2)
          rw [indicator_of_notMem hy,indicator_of_notMem hy']
  · rw [indicator_of_notMem ht]
    refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y => ?_)).symm
    exact indicator_of_notMem (fun h : (t,y) ∈ A => ht h.1) _

end OpticalFunction.LevelChart

namespace OpticalFunction

open LevelChart

variable (Q : P.OpticalFunction) [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] {c r s : ℝ}

/-- The face measure is finite near every point of the product, the caps included. -/
theorem faceMeasure_near (hr : 0 ≤ r) (hs : s ≤ P.S) {p : ℝ × M} (hp : p ∈ P.carrier) :
    ∃ O ∈ 𝓝 p, Q.faceMeasure c r s O < ⊤ := by
  obtain ⟨X,hX⟩ := Q.exists_levelChart hp
  let κ : ℝ × M → ℝ × ℝ × R₂ := fun p => (p.1,X.split (X.chart p.1 p.2))
  have hκ : ContinuousOn κ (P.carrier ∩ X.source) := continuous_fst.continuousOn.prodMk
    (X.split.continuous.comp_continuousOn X.smooth.continuousOn)
  have hκ' {q : ℝ × ℝ × R₂} (hq : q ∈ X.range) : κ (X.point q) = q := by
    refine Prod.ext rfl ?_
    change X.split (X.chart q.1 ((X.chart q.1).symm (X.split.symm q.2))) = _
    rw [(X.chart q.1).right_inv ((X.mem_target q.1 hq.1.1 q.2).mp hq.2),
      X.split.apply_symm_apply]
  have hq₀ : κ p ∈ X.range := by
    refine ⟨⟨hp.1,mem_univ _⟩,(X.mem_target p.1 hp.1 _).mpr ?_⟩
    rw [X.split.symm_apply_apply]
    exact (X.chart p.1).map_source ((X.mem_source p.1 hp.1 p.2).mp hX)
  let C := X.density (κ p) + 1
  obtain ⟨V,hV,hpV,hVC⟩ := mem_nhdsWithin.mp ((X.density_continuousOn _ hq₀).eventually
    (gt_mem_nhds (lt_add_one (X.density (κ p)))))
  let W := V ∩ Metric.ball (κ p) 1
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp hκ W (hV.inter Metric.isOpen_ball)
  have hpO : p ∈ O := (he.subset ⟨⟨hpV,Metric.mem_ball_self one_pos⟩,hp,hX⟩ : p ∈ O ∩ _).1
  have hU : IsOpen (O ∩ X.source) := hO.inter X.source_open
  refine ⟨O ∩ X.source,hU.mem_nhds ⟨hpO,hX⟩,?_⟩
  let N : Set (ℝ × R₂) := Metric.ball (p.1,(κ p).2.2) 1
  have h₁ : Q.faceMeasure c r s (O ∩ X.source) ≤ ENNReal.ofReal C * volume N := by
    rw [← lintegral_indicator_one hU.measurableSet,X.lintegral_faceMeasure hr hs
      (measurable_one.indicator hU.measurableSet)
      (support_indicator_subset.trans inter_subset_right)]
    refine (setLIntegral_mono' (g := N.indicator fun _ => ENNReal.ofReal C) ?_ fun a ha => ?_).trans
      ((setLIntegral_le_lintegral _ _).trans ?_)
    · exact (measurableSet_Ioo.preimage measurable_fst).inter (X.target_open.preimage
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).measurableSet
    · have hq : (a.1,c,a.2) ∈ X.range :=
        ⟨⟨Icc_subset_Icc hr hs (Ioo_subset_Icc_self ha.1),mem_univ _⟩,ha.2⟩
      by_cases h : X.point (a.1,c,a.2) ∈ O ∩ X.source
      · have h₂ : κ (X.point (a.1,c,a.2)) ∈ W :=
          (he.symm.subset ⟨h.1,point_mem hq⟩ : X.point (a.1,c,a.2) ∈ _ ∩ _).1
        rw [hκ' hq] at h₂
        have h₃ : a ∈ N := by
          have h₄ := h₂.2
          rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff] at h₄
          rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
          exact ⟨h₄.1,h₄.2.2⟩
        rw [indicator_of_mem h,indicator_of_mem h₃,Pi.one_apply,one_mul]
        exact ENNReal.ofReal_le_ofReal (hVC ⟨h₂.1,hq⟩ : X.density _ < _).le
      · rw [indicator_of_notMem h,zero_mul]
        exact zero_le
    · rw [lintegral_indicator Metric.isOpen_ball.measurableSet,setLIntegral_const]
  exact h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

/-- The face measure is locally finite. -/
theorem faceMeasure_locallyFinite (hr : 0 ≤ r) (hs : s ≤ P.S) :
    IsLocallyFiniteMeasure (Q.faceMeasure c r s) := by
  refine ⟨fun p => ?_⟩
  by_cases hp : p ∈ P.carrier
  · exact Q.faceMeasure_near hr hs hp
  · have hc : IsOpen P.carrierᶜ := (isClosed_Icc.prod isClosed_univ).isOpen_compl
    refine ⟨P.carrierᶜ,hc.mem_nhds hp,?_⟩
    have h₁ : P.carrierᶜ ∩ Ioo r s ×ˢ univ = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      hq.1 ⟨Icc_subset_Icc hr hs (Ioo_subset_Icc_self hq.2.1),mem_univ _⟩
    rw [faceMeasure,Measure.restrict_apply hc.measurableSet,h₁,measure_empty]
    exact ENNReal.zero_lt_top

end OpticalFunction

namespace Region

variable (R : P.Region) [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The face measure of a region is locally finite. -/
theorem faceMeasure_locallyFinite : IsLocallyFiniteMeasure R.faceMeasure := by
  rcases h : R.level with _ | ⟨Q,c⟩
  · rw [R.faceMeasure_whole h]
    infer_instance
  · rw [R.faceMeasure_optical h]
    exact Q.faceMeasure_locallyFinite R.nonneg R.le

/-- The face measure is finite on compact sets. -/
theorem faceMeasure_compact {K : Set (ℝ × M)} (hK : IsCompact K) : R.faceMeasure K < ⊤ := by
  have := R.faceMeasure_locallyFinite
  exact hK.measure_lt_top

end Region

end Curvature.ProductSlab.NormalProduct
