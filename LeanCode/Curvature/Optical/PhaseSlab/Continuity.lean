import Curvature.Measure.Coarea.Regular
import Curvature.Optical.PhaseSlab.Families

/-!
# Continuity of the integrals over regular levels

For the section measures of `st:fm136-1:optical-slab`. The integral of a continuous function with
compact support over the levels of a regular function is continuous in the level. In an adapted
chart it is an integral over the free coordinates, and a partition of unity gives the general
case. By the coarea formula the integral is then a limit of difference quotients of volumes.
-/

open Filter MeasureTheory Set Topology Module Manifold IsManifold
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ} (h : RegularLevel g U u)
    {χ : OpenPartialHomeomorph M E} {φ : E → ℝ}

set_option backward.isDefEq.respectTransparency false

theorem adapted_continuous (X : h.Folio) (hφ : Bump (χ.target ∩ χ.symm ⁻¹' X.chart.source) φ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ s, ∫⁻ p, lift χ φ p ∂h.slice s = ENNReal.ofReal (F s) := by
  let a := stdOrthonormalBasis ℝ E
  let ρ := (MetricCoordinates.fromAtlas X.smooth).density a g
  let W : Set E := X.chart.target ∩ X.chart.symm ⁻¹' χ.source
  let G : E → ℝ := fun z => φ (χ (X.chart.symm z)) * ρ z
  let H : E → ℝ := W.indicator G
  have hin {z : E} (hz : z ∈ W) : H z = G z := indicator_of_mem hz G
  have hout {z : E} (hz : z ∉ W) : H z = 0 := indicator_of_notMem hz G
  let C : Set E := X.chart '' (χ.symm '' tsupport φ)
  have hW : IsOpen W := X.chart.isOpen_inter_preimage_symm χ.open_source
  have hC : IsCompact C := by
    refine (hφ.compact.isCompact.image_of_continuousOn
      (χ.continuousOn_symm.mono fun y hy => (hφ.support hy).1)).image_of_continuousOn
        (X.chart.continuousOn.mono ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact (hφ.support hy).2
  have hCW : C ⊆ W := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    have hy' := hφ.support hy
    refine ⟨X.chart.map_source hy'.2,?_⟩
    rw [mem_preimage,X.chart.left_inv hy'.2]
    exact χ.map_target hy'.1
  have hH {z : E} (hz : z ∉ C) : H z = 0 := by
    by_cases hw : z ∈ W
    · have h0 : φ (χ (X.chart.symm z)) = 0 := by
        by_contra hn
        refine hz ⟨X.chart.symm z,⟨χ (X.chart.symm z),subset_tsupport _ hn,χ.left_inv hw.2⟩,
          X.chart.right_inv hw.1⟩
      exact (hin hw).trans ((congrArg (· * ρ z) h0).trans (zero_mul _))
    · exact hout hw
  have hρ : ContinuousOn ρ X.chart.target := Coarea.density_continuous a h.metric X.smooth
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hw : z ∈ W
    · have h1 : ContinuousAt G z :=
        (hφ.continuous.continuousAt.comp ((χ.continuousAt hw.2).comp
          (X.chart.continuousAt_symm hw.1))).mul
            (hρ.continuousAt (X.chart.open_target.mem_nhds hw.1))
      refine h1.congr ?_
      filter_upwards [hW.mem_nhds hw] with y hy
      exact (hin hy).symm
    · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hz => hw (hCW hz)] with y hy
      exact (hH hy).symm
  have hρ0 (z) : 0 ≤ ρ z := Real.sqrt_nonneg _
  have hH0 (z) : 0 ≤ H z := indicator_nonneg (fun z _ => mul_nonneg (hφ.nonneg _) (hρ0 z)) z
  have hs : Function.support (lift χ φ) ⊆ X.chart.source := by
    intro x hx
    by_cases hx' : x ∈ χ.source
    · rw [Function.mem_support,lift_of_mem hx'] at hx
      have hn : φ (χ x) ≠ 0 := fun h0 => hx (by rw [h0,ENNReal.ofReal_zero])
      have hy := (hφ.support (subset_tsupport _ hn)).2
      rwa [mem_preimage,χ.left_inv hx'] at hy
    · exact (hx (lift_of_notMem hx' _)).elim
  have hi (z : E) : h.integrand a X (lift χ φ) z = ENNReal.ofReal (H z) := by
    by_cases hz : z ∈ X.chart.target
    · rw [RegularLevel.integrand,indicator_of_mem hz]
      by_cases hy : X.chart.symm z ∈ χ.source
      · rw [lift_of_mem hy,← ENNReal.ofReal_mul (hφ.nonneg _)]
        exact congrArg ENNReal.ofReal (hin ⟨hz,hy⟩).symm
      · rw [lift_of_notMem hy,zero_mul,hout fun hw => hy hw.2,ENNReal.ofReal_zero]
    · have h0 : H z = 0 := hout fun hw => hz hw.1
      rw [RegularLevel.integrand,indicator_of_notMem hz,h0,ENNReal.ofReal_zero]
  let K : Set (RegularLevel.Free E) := (fun z => (h.split z).2) '' C
  have hK : IsCompact K := hC.image (continuous_snd.comp h.split.continuous)
  have hv (s : ℝ) (y : RegularLevel.Free E) (hy : y ∉ K) : H (h.split.symm (s,y)) = 0 :=
    hH fun hz => hy ⟨_,hz,by simp⟩
  have hc : Continuous fun z : ℝ × RegularLevel.Free E => H (h.split.symm z) :=
    hHc.comp h.split.symm.continuous
  refine ⟨fun s => ∫ y : RegularLevel.Free E, H (h.split.symm (s,y)),?_,fun s => ?_⟩
  · refine continuousOn_univ.mp ?_
    exact continuousOn_integral_of_compact_support hK (f := fun s y => H (h.split.symm (s,y)))
      hc.continuousOn fun s y _ hy => hv s y hy
  · rw [h.lintegral_section a X (measurable_lift χ hφ.continuous) hs]
    simp only [hi]
    have hcs : Continuous fun y : RegularLevel.Free E => H (h.split.symm (s,y)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    exact (ofReal_integral_eq_lintegral_ofReal
      (hcs.integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hv s)))
      (.of_forall fun y => hH0 _)).symm

/-- The integral of a bump over the levels is continuous and finite. -/
theorem level_continuous (hφ : Bump (χ.target ∩ χ.symm ⁻¹' U) φ) :
    (Continuous fun s => ∫⁻ p, lift χ φ p ∂h.slice s) ∧ ∀ s, ∫⁻ p, lift χ φ p ∂h.slice s < ⊤ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  let V (X : h.Folio) : Set E := χ.target ∩ χ.symm ⁻¹' X.chart.source
  have hV (X) : IsOpen (V X) := χ.isOpen_inter_preimage_symm X.chart.open_source
  obtain ⟨t,ht⟩ := hφ.compact.isCompact.elim_finite_subcover V hV fun y hy => by
    have hy' := hφ.support hy
    obtain ⟨X,hX⟩ := h.adapted hy'.2
    exact mem_iUnion.mpr ⟨X,hy'.1,hX⟩
  let X (i : Fin t.card) : h.Folio := (t.equivFin.symm i).val
  obtain ⟨f,hf,h1,hr,hc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i => hV (X i)) hφ.compact.isCompact (ht.trans fun y hy => by
      obtain ⟨Y,hY,hy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion.mpr ⟨t.equivFin ⟨Y,hY⟩,by simpa [X] using hy⟩)
  have hb (i) : Bump (V (X i)) fun y => f i y * φ y :=
    ⟨(f i).continuous.mul hφ.continuous,fun y => mul_nonneg (hr i y).1 (hφ.nonneg y),
      (hc i).mul_right,(tsupport_mul_subset_left).trans (hf i)⟩
  have he : lift χ φ = fun p => ∑ i, lift χ (fun y => f i y * φ y) p := by
    funext p
    by_cases hp : p ∈ χ.source
    · simp only [lift_of_mem hp]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hb i).nonneg _,← Finset.sum_mul]
      by_cases h0 : φ (χ p) = 0
      · rw [h0,mul_zero]
      · have h2 : ∑ i, f i (χ p) = 1 := by
          simpa using h1 (subset_tsupport _ h0)
        rw [h2,one_mul]
    · simp only [lift_of_notMem hp,Finset.sum_const_zero]
  choose F hF hFe using fun i => adapted_continuous h (X i) (hb i)
  have hs (s) : ∫⁻ p, lift χ φ p ∂h.slice s = ∑ i, ENNReal.ofReal (F i s) := by
    rw [he,lintegral_finsetSum _ fun i _ => measurable_lift χ (hb i).continuous]
    exact Finset.sum_congr rfl fun i _ => hFe i s
  simp only [hs]
  exact ⟨continuous_finsetSum _ fun i _ => ENNReal.continuous_ofReal.comp (hF i),
    fun s => ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top⟩

/-- Averages over shrinking intervals on the right of a point. -/
theorem average_limit {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ r, 0 ≤ F r) (s : ℝ) :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞) *
      ∫⁻ r in Ioo s (s + 1/((n:ℝ)+1)), ENNReal.ofReal (F r)) atTop
        (𝓝 (ENNReal.ofReal (F s))) := by
  have hd : HasDerivAt (fun x => ∫ r in s..x, F r) (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (div_pos one_pos n.cast_add_one_pos).ne'⟩
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (hd.tendsto_slope_zero.comp ht)
  refine h.congr fun n => ?_
  have hn : (0:ℝ) < 1/((n:ℝ)+1) := div_pos one_pos n.cast_add_one_pos
  have hi : IntegrableOn F (Ioo s (s + 1/((n:ℝ)+1))) :=
    (hF.integrableOn_Icc (a := s) (b := s + 1/((n:ℝ)+1))).mono_set Ioo_subset_Icc_self
  rw [Function.comp_apply,Function.comp_apply,intervalIntegral.integral_same,sub_zero,
    smul_eq_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0),
    intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
  congr 1
  rw [one_div,inv_inv,← ENNReal.ofReal_natCast]
  push_cast
  rfl

/-- For a function on the whole manifold the level integral is the derivative of the volume
between two levels. -/
theorem level_limit [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : OrthonormalBasis ι ℝ E) (h : RegularLevel g univ u) (hφ : Bump χ.target φ) (s : ℝ) :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ p,
      (u ⁻¹' Ioo s (s + 1/((n:ℝ)+1))).indicator (lift χ φ) p ∂h.metric.volumeMeasure a)
        atTop (𝓝 (∫⁻ p, lift χ φ p ∂h.slice s)) := by
  have hφ' : Bump (χ.target ∩ χ.symm ⁻¹' univ) φ := by simpa using hφ
  obtain ⟨hc,hf⟩ := level_continuous h hφ'
  let Φ (s : ℝ) : ℝ≥0∞ := ∫⁻ p, lift χ φ p ∂h.slice s
  have hF : Continuous fun s => (Φ s).toReal := ENNReal.continuousOn_toReal.comp_continuous hc
    fun s => (hf s).ne
  have hF' (s) : ENNReal.ofReal (Φ s).toReal = Φ s := ENNReal.ofReal_toReal (hf s).ne
  have hu : Continuous u := continuousOn_univ.mp h.smooth.continuousOn
  have hm := measurable_lift χ hφ.continuous
  have hl := average_limit hF (fun _ => ENNReal.toReal_nonneg) s
  simp only [hF'] at hl
  refine hl.congr fun n => congrArg _ ?_
  have hI : MeasurableSet (Ioo s (s + 1/((n:ℝ)+1))) := measurableSet_Ioo
  have hd := (h.disintegrate a (hm.indicator (hu.measurable hI))).2
  rw [Measure.restrict_univ] at hd
  rw [hd,← lintegral_indicator hI]
  refine lintegral_congr fun r => ?_
  rw [h.lintegral_slice r (hm.indicator (hu.measurable hI))]
  by_cases hr : r ∈ Ioo s (s + 1/((n:ℝ)+1))
  · rw [indicator_of_mem hr]
    change ∫⁻ p, lift χ φ p ∂h.slice r = _
    rw [h.lintegral_slice r hm]
    refine lintegral_congr fun p => ?_
    rw [indicator_of_mem (show p.val ∈ u ⁻¹' Ioo s (s + 1/((n:ℝ)+1)) by
      rw [mem_preimage,p.property.2]; exact hr)]
  · rw [indicator_of_notMem hr]
    refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun p => ?_)).symm
    rw [indicator_of_notMem (show p.val ∉ u ⁻¹' Ioo s (s + 1/((n:ℝ)+1)) by
      rw [mem_preimage,p.property.2]; exact hr),zero_mul]
    rfl

end Curvature.Optical.PhaseSlab
