import Curvature.Measure.Coarea.NullMeasures
import Curvature.Measure.Coarea.NullTransport
import Curvature.Measure.Coarea.NullTransport.Charts

/-!
# The slab measures in a transported foliation chart

`sc:coarea:ambient-null-adjoint`(a). In the coordinates `(r,s,y)` of a
transported foliation chart, `dV = nbJ dr ds dy` and `dt dμ = bJ dr ds dy`.
The disintegration by the sheets reduces both identities to the transported
charts of the sheets, and Tonelli assembles the three integrals.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Coarea
open NullSetting

local notation "F" => 𝓘(ℝ,ℝ × (ℝ × Plane))

section Continuity

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {h : NullSetting (V := V) I g J t P j u} [IsManifold I ∞ M]
    {J' : Set ℝ} {W : Set (ℝ × Plane)} (Φ : TransportedFoliation h J' W)

theorem TransportedFoliation.density_continuous : ContinuousOn Φ.density Φ.source := by
  have hγ (i k : Fin 2) : ContinuousOn (fun z => Φ.gamma z i k) Φ.source := by
    refine (pullback_regular h.metric.toSmoothMetric Φ.source_open.uniqueDiffOn Φ.smooth
      ((0,(0,TransportedChart.basis i)) : ℝ × (ℝ × Plane))
      (0,(0,TransportedChart.basis k))).continuousOn.congr fun z hz => ?_
    change _ = g (Φ.toFun z) (mfderivWithin F I Φ.toFun Φ.source z _)
      (mfderivWithin F I Φ.toFun Φ.source z _)
    rw [mfderivWithin_of_isOpen Φ.source_open hz]
    rfl
  have hd : ContinuousOn (fun z => (Φ.gamma z).det) Φ.source := by
    simp only [Matrix.det_fin_two]
    exact ((hγ 0 0).mul (hγ 1 1)).sub ((hγ 0 1).mul (hγ 1 0))
  exact Real.continuous_sqrt.comp_continuousOn hd

end Continuity

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {h : NullSetting (V := V) I g J t P j u}
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J' : Set ℝ} {W : Set (ℝ × Plane)} (Φ : TransportedFoliation h J' W)

namespace TransportedFoliation

/-- A measure disintegrated by the sheets with weight `w` has density `wJ`. -/
theorem lintegral_chart {μ : Measure M} {w : M → ℝ} (D : SheetDisintegration μ h.nuT w)
    {G : M → ℝ≥0∞} (hG : Measurable G) (hs : Function.support G ⊆ Φ.target) :
    ∫⁻ p, G p ∂μ = ∫⁻ z in Φ.source, G (Φ.toFun z) *
      ENNReal.ofReal (w (Φ.toFun z) * Φ.density z) := by
  let R : ℝ × (ℝ × Plane) → ℝ≥0∞ := fun z => G (Φ.toFun z) *
    ENNReal.ofReal (w (Φ.toFun z) * Φ.density z)
  let K : ℝ × (ℝ × Plane) → ℝ≥0∞ := Φ.source.indicator R
  have ho := Φ.source_open.measurableSet
  have hK : Measurable K := by
    have h₁ : Measurable (Φ.source.restrict Φ.toFun) :=
      (continuousOn_iff_continuous_restrict.mp Φ.smooth.continuousOn).measurable
    have h₂ : Measurable (Φ.source.restrict Φ.density) :=
      (continuousOn_iff_continuous_restrict.mp Φ.density_continuous).measurable
    refine measurable_of_restrict_of_restrict_compl ho ?_ ?_
    · have e : Φ.source.restrict K = fun z => G (Φ.toFun z.val) *
          ENNReal.ofReal (w (Φ.toFun z.val) * Φ.density z.val) :=
        funext fun z => indicator_of_mem z.property R
      rw [e]
      exact (hG.comp h₁).mul ((D.measurable.comp h₁).mul h₂).ennreal_ofReal
    · have e : Φ.sourceᶜ.restrict K = fun _ => 0 :=
        funext fun z => indicator_of_notMem z.property R
      rw [e]
      exact measurable_const
  have hsheet (s : ℝ) : ∫⁻ q, G q.val * ENNReal.ofReal (w q.val) ∂h.nuT s =
      ∫⁻ r, ∫⁻ y, K (r,(s,y)) := by
    have hin (r : ℝ) (y : Plane) : K (r,(s,y)) =
        J'.indicator (fun r => (sliceDomain W s).indicator (fun y => G (Φ.toFun (r,(s,y))) *
          ENNReal.ofReal (w (Φ.toFun (r,(s,y))) * Φ.density (r,(s,y)))) y) r := by
      by_cases hr : r ∈ J'
      · by_cases hy : y ∈ sliceDomain W s
        · rw [indicator_of_mem hr,indicator_of_mem hy]
          exact indicator_of_mem (Φ.source_eq ▸ ⟨hr,hy⟩ : (r,(s,y)) ∈ Φ.source) _
        · rw [indicator_of_mem hr,indicator_of_notMem hy]
          exact indicator_of_notMem (fun hz => hy (by rw [Φ.source_eq] at hz; exact hz.2)) _
      · rw [indicator_of_notMem hr]
        exact indicator_of_notMem (fun hz => hr (by rw [Φ.source_eq] at hz; exact hz.1)) _
    have hW : MeasurableSet (sliceDomain W s) :=
      (Φ.open_space.preimage (continuous_const.prodMk continuous_id)).measurableSet
    have hr (r : ℝ) : ∫⁻ y, K (r,(s,y)) = J'.indicator (fun r => ∫⁻ y in sliceDomain W s,
        G (Φ.toFun (r,(s,y))) *
          ENNReal.ofReal (w (Φ.toFun (r,(s,y))) * Φ.density (r,(s,y)))) r := by
      by_cases hr : r ∈ J'
      · rw [indicator_of_mem hr,← lintegral_indicator hW]
        exact lintegral_congr fun y => (hin r y).trans (indicator_of_mem hr _)
      · rw [indicator_of_notMem hr]
        exact (lintegral_congr fun y => (hin r y).trans
          (indicator_of_notMem hr _)).trans lintegral_zero
    simp only [hr]
    rw [lintegral_indicator Φ.open_time.measurableSet]
    by_cases hne : Nonempty (Sheet u s)
    · have hF : Measurable fun q : Sheet u s => G q.val * ENNReal.ofReal (w q.val) :=
        (hG.comp measurable_subtype_coe).mul
          (D.measurable.comp measurable_subtype_coe).ennreal_ofReal
      have hS : Function.support (fun q : Sheet u s => G q.val * ENNReal.ofReal (w q.val)) ⊆
          (Φ.restrict s).target := fun q hq => hs (left_ne_zero_of_mul hq)
      rw [(Φ.restrict s).lintegral_nuT hF hS]
      refine setLIntegral_congr_fun Φ.open_time.measurableSet fun r hr =>
        setLIntegral_congr_fun hW fun y hy => ?_
      have hz : (r,y) ∈ J' ×ˢ sliceDomain W s := ⟨hr,hy⟩
      have he : ((Φ.restrict s).toFun (r,y)).val = Φ.toFun (r,(s,y)) := Φ.restrict_apply s hz
      have hd : (Φ.restrict s).density (r,y) = Φ.density (r,(s,y)) := Φ.density_restrict s hz
      rw [he,hd,mul_assoc,← ENNReal.ofReal_mul (D.nonneg _)]
    · haveI : IsEmpty (Sheet u s) := not_nonempty_iff.mp hne
      have h₀ : h.nuT s = 0 := Measure.eq_zero_of_isEmpty _
      rw [h₀,lintegral_zero_measure]
      refine ((setLIntegral_congr_fun Φ.open_time.measurableSet fun r hr => ?_).trans
        lintegral_zero).symm
      have he : sliceDomain W s = ∅ := eq_empty_of_forall_notMem fun y hy =>
        hne ⟨⟨Φ.toFun (r,(s,y)),Φ.label _ (Φ.source_eq ▸ ⟨hr,hy⟩)⟩⟩
      rw [he,Measure.restrict_empty,lintegral_zero_measure]
  rw [D.disintegrate G hG,lintegral_congr hsheet,← lintegral_indicator ho]
  have hswap : Measurable (fun z : ℝ × ℝ => ∫⁻ y, K (z.2,(z.1,y))) :=
    Measurable.lintegral_prod_right' (f := fun z : (ℝ × ℝ) × Plane => K (z.1.2,(z.1.1,z.2)))
      (hK.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  change _ = ∫⁻ z, K z
  rw [Measure.volume_eq_prod,lintegral_prod _ hK.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hr : Measurable fun q : ℝ × Plane => K (r,q) := hK.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod]
  exact (lintegral_prod _ hr.aemeasurable).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)

/-- `dV = nbJ dr ds dy`. -/
theorem volume_chart {G : M → ℝ≥0∞} (hG : Measurable G) (hs : Function.support G ⊆ Φ.target) :
    ∫⁻ p, G p ∂h.toTemporalSlab.dV a = ∫⁻ z in Φ.source, G (Φ.toFun z) *
      ENNReal.ofReal (h.n (Φ.toFun z) * h.b (Φ.toFun z) * Φ.density z) :=
  Φ.lintegral_chart (h.volume_disintegration_time a) hG hs

omit [MeasurableSpace E] [BorelSpace E] in
/-- `dt dμ = bJ dr ds dy`. -/
theorem joint_chart {G : M → ℝ≥0∞} (hG : Measurable G) (hs : Function.support G ⊆ Φ.target) :
    ∫⁻ p, G p ∂h.toTemporalSlab.joint b = ∫⁻ z in Φ.source, G (Φ.toFun z) *
      ENNReal.ofReal (h.b (Φ.toFun z) * Φ.density z) :=
  Φ.lintegral_chart (h.joint_disintegration b) hG hs

end TransportedFoliation

end Curvature.Coarea
