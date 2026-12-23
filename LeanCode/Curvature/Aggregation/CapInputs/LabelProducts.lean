import Curvature.Aggregation.CapInputs.LabelCharts

/-!
# The slab volume and products in the section labels

The inverse chart of Definition `st:fm137-1:physical-cap-input` is continuous along the rays and
smooth on the slices, so it is jointly Borel. In the labels the slab volume is `n b J dt dz`. The
three products of Lemma `st:fd139-1:ray-product` use only the comparison of the section metric.
-/

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs.LabelChart

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.Buffer (gram)
open TransportCap

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {v : ℝ × Space → ℝ} {K : ℝ} (c : LabelChart D v K)

/-- The inverse chart with the time projected to `[0,S]`. -/
def slide (q : ℝ × (ℝ × Plane)) : ℝ × Space := c.point (projIcc 0 S hS.le q.1,q.2)

theorem slide_mem (q : ℝ × (ℝ × Plane)) : (c.slide q).1 ∈ Icc 0 S :=
  (projIcc 0 S hS.le q.1).property

theorem slide_eq {q : ℝ × (ℝ × Plane)} (hq : q.1 ∈ Icc 0 S) : c.slide q = c.point q := by
  rw [slide,projIcc_of_mem hS.le hq]

/-- The inverse chart is jointly Borel. -/
theorem slide_measurable : Measurable c.slide := by
  have h : Measurable (Function.uncurry fun (t : ℝ) (z : ℝ × Plane) =>
      c.x (projIcc 0 S hS.le t) z) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun z => ?_) fun t =>
      (c.smooth_x _ (projIcc 0 S hS.le t).property).continuous.measurable
    have h1 : ContinuousOn (fun r => c.x r z) (Icc 0 S) :=
      fun t ht => (c.ray z t ht).continuousWithinAt
    exact h1.comp_continuous (RayChart.clamp_continuous hS) fun t =>
      (projIcc 0 S hS.le t).property
  exact ((RayChart.clamp_continuous hS).measurable.comp measurable_fst).prodMk h

/-- A function which is Borel on the slab is jointly Borel in time and labels. -/
theorem pull_measurable {Z : Type*} [MeasurableSpace Z] {f : ℝ × Space → Z}
    (hf : Measurable ((Icc 0 S ×ˢ univ).restrict f)) : Measurable fun q => f (c.slide q) :=
  hf.comp (f := fun q => (⟨c.slide q,c.slide_mem q,mem_univ _⟩ : ↥(Icc 0 S ×ˢ (univ : Set Space))))
    c.slide_measurable.subtype_mk

/-- The label derivatives of the inverse chart are jointly Borel. -/
theorem tangent_measurable (w : Plane) :
    Measurable fun q : ℝ × (ℝ × Plane) => c.tangent (projIcc 0 S hS.le q.1) q.2 w := by
  let f (n : ℕ) (q : ℝ × (ℝ × Plane)) : Space :=
    (n:ℝ) • ((c.slide (q.1,q.2 + (n:ℝ)⁻¹ • ((0:ℝ),w))).2 - (c.slide q).2)
  refine measurable_of_tendsto_metrizable (f := f) (fun n => ?_) (tendsto_pi_nhds.mpr fun q => ?_)
  · have h : Measurable fun q : ℝ × (ℝ × Plane) => (q.1,q.2 + (n:ℝ)⁻¹ • ((0:ℝ),w)) := by fun_prop
    exact ((c.slide_measurable.comp h).snd.sub c.slide_measurable.snd).const_smul (n:ℝ)
  · have hd : HasFDerivAt (c.x (projIcc 0 S hS.le q.1))
        (fderiv ℝ (c.x (projIcc 0 S hS.le q.1)) q.2) q.2 :=
      ((c.smooth_x _ (projIcc 0 S hS.le q.1).property).differentiable (by simp) q.2).hasFDerivAt
    exact hd.lim ((0:ℝ),w) (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)

theorem areaDensity_measurable :
    Measurable fun q : ℝ × (ℝ × Plane) => c.areaDensity (projIcc 0 S hS.le q.1) q.2 := by
  haveI : ProperSpace (Space →L[ℝ] Space →L[ℝ] ℝ) :=
    FiniteDimensional.proper_real (Space →L[ℝ] Space →L[ℝ] ℝ)
  have hg : Measurable fun q => D.slice (c.slide q) :=
    c.pull_measurable (slice_continuousOn D).restrict.measurable
  have he (u w : Plane) : Measurable fun q : ℝ × (ℝ × Plane) => D.slice (c.slide q)
      (c.tangent (projIcc 0 S hS.le q.1) q.2 u) (c.tangent (projIcc 0 S hS.le q.1) q.2 w) := by
    have h : Continuous fun a : (Space →L[ℝ] Space →L[ℝ] ℝ) × Space × Space => a.1 a.2.1 a.2.2 := by
      fun_prop
    exact h.measurable.comp (hg.prodMk ((c.tangent_measurable u).prodMk (c.tangent_measurable w)))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd (q : ℝ × (ℝ × Plane)) : c.areaDensity (projIcc 0 S hS.le q.1) q.2 =
      √(gram (D.slice (c.slide q)) (c.tangent (projIcc 0 S hS.le q.1) q.2)).det := rfl
  simp only [hd,Matrix.det_fin_two]
  exact (((he (e 0) (e 0)).mul (he (e 1) (e 1))).sub ((he (e 0) (e 1)).mul (he (e 1) (e 0)))).sqrt

theorem density_measurable (h : Regular D v) :
    Measurable fun q : ℝ × (ℝ × Plane) => c.density (projIcc 0 S hS.le q.1,q.2) := by
  have hn : Measurable fun q => D.n (c.slide q) :=
    c.pull_measurable (lapse_continuousOn D).restrict.measurable
  have hb : Measurable fun q => TransportCap.lapse D v (c.slide q) :=
    c.pull_measurable (h.lapse_continuous.restrict).measurable
  exact (hn.mul hb).mul c.areaDensity_measurable

/-- The spacetime volume has the density `n b J` in `dt dz`. -/
theorem lintegral_volume (h : Regular D v) {f : ℝ × Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂slabVolume D = ∫⁻ z : ℝ × Plane, ∫⁻ t in Icc 0 S,
      ENNReal.ofReal (c.density (t,z)) * f (c.point (t,z)) := by
  let G (q : ℝ × (ℝ × Plane)) : ℝ≥0∞ :=
    ENNReal.ofReal (c.density (projIcc 0 S hS.le q.1,q.2)) * f (c.slide q)
  have hG : Measurable G :=
    (c.density_measurable h).ennreal_ofReal.mul (hf.comp c.slide_measurable)
  have he {t : ℝ} (ht : t ∈ Icc 0 S) (z : ℝ × Plane) :
      G (t,z) = ENNReal.ofReal (c.density (t,z)) * f (c.point (t,z)) := by
    change ENNReal.ofReal (c.density (projIcc 0 S hS.le t,z)) * f (c.slide (t,z)) = _
    rw [c.slide_eq (q := (t,z)) ht,projIcc_of_mem hS.le ht]
  have h1 : ∫⁻ p, f p ∂slabVolume D = ∫⁻ t in Icc 0 S, ∫⁻ z, G (t,z) := by
    rw [lintegral_slabVolume _ hf]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hn : Measurable fun x : Space => ENNReal.ofReal (D.n (t,x)) :=
      ((lapse_continuousOn D).comp_continuous (f := fun x : Space => (t,x)) (by fun_prop)
        fun x => ⟨ht,mem_univ _⟩).measurable.ennreal_ofReal
    have hs : Measurable fun x : Space => ENNReal.ofReal (D.n (t,x)) * f (t,x) :=
      hn.mul (hf.comp measurable_prodMk_left)
    refine (c.lintegral_slice h ht hs).trans (lintegral_congr fun z => ?_)
    have hn0 : 0 ≤ D.n (t,c.x t z) := (D.positive t ht _).le
    have hb0 : 0 ≤ TransportCap.lapse D v (t,c.x t z) := (h.lapse_pos (p := (t,c.x t z)) ht).le
    rw [he ht]
    change _ = ENNReal.ofReal (D.n (t,c.x t z) * TransportCap.lapse D v (t,c.x t z) *
      c.areaDensity t z) * _
    rw [ENNReal.ofReal_mul (mul_nonneg hn0 hb0),ENNReal.ofReal_mul hn0]
    change ENNReal.ofReal (c.areaDensity t z) * (ENNReal.ofReal (D.n (t,c.x t z)) *
      f (t,c.x t z) * ENNReal.ofReal (TransportCap.lapse D v (t,c.x t z))) = _ * f (t,c.x t z)
    ring
  rw [h1,lintegral_lintegral_swap hG.aemeasurable]
  exact lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Icc fun t ht => he ht z

variable {W W' : Type*} [ENorm W] [ENorm W'] {M : ℝ × Space → W} {Z : ℝ × Space → W'}

/-- The square of the spacetime norm in the labels. -/
theorem square_volume (h : Regular D v)
    (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖Z p‖ₑ)) :
    eLpNorm Z 2 (slabVolume D) ^ 2 = ∫⁻ z : ℝ × Plane, ∫⁻ t in Icc 0 S,
      ENNReal.ofReal (c.density (t,z)) * ‖Z (c.point (t,z))‖ₑ ^ 2 := by
  have hA : MeasurableSet (Icc 0 S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  let f : ℝ × Space → ℝ≥0∞ := (Icc 0 S ×ˢ univ).indicator fun p => ‖Z p‖ₑ
  have hf : Measurable f := extend_measurable hA hZ
  have hs : ∀ᵐ p ∂slabVolume D, p ∈ Icc 0 S ×ˢ (univ : Set Space) := by
    refine mem_ae_iff.mpr ?_
    rw [slabVolume_eq]
    exact withDensity_absolutelyContinuous _ _ (flatVolume_compl D)
  have h1 : ∫⁻ p, ‖Z p‖ₑ ^ 2 ∂slabVolume D = ∫⁻ p, f p ^ 2 ∂slabVolume D :=
    lintegral_congr_ae (hs.mono fun p hp => by
      change _ = (Icc 0 S ×ˢ univ).indicator (fun p => ‖Z p‖ₑ) p ^ 2
      rw [indicator_of_mem hp])
  rw [square_norm,h1,c.lintegral_volume h (hf.pow_const 2)]
  refine lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  change _ * (Icc 0 S ×ˢ univ).indicator (fun p => ‖Z p‖ₑ) (c.point (t,z)) ^ 2 = _
  rw [indicator_of_mem (show c.point (t,z) ∈ Icc 0 S ×ˢ univ from ⟨ht,mem_univ _⟩)]

/-- The products of Lemma `st:fd139-1:ray-product` in the section labels. The fields enter only
through their lengths, which are Borel on the slab. -/
theorem products (h : Regular D v) (hK : 1 ≤ K)
    (hn : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → D.n p ∈ Icc (1/2 : ℝ) 1)
    (hb : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → TransportCap.lapse D v p ∈ Icc (1/2 : ℝ) (5/4))
    (hM : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖M p‖ₑ))
    (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖Z p‖ₑ)) :
    eLpNorm Z 2 (slabVolume D) ≤ ENNReal.ofReal √(2 * K * S) * c.R Z ∧
    eLpNorm (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) 2 (slabVolume D) ≤
      ENNReal.ofReal √(2 * K) * (c.Q M * c.R Z) ∧
    c.one (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) ≤
      ENNReal.ofReal √(4 * K) * (c.Q M * eLpNorm Z 2 (slabVolume D)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let μ : Measure ℝ := volume.restrict (Icc 0 S)
  let m (q : ℝ × (ℝ × Plane)) : ℝ≥0∞ := ‖M (c.slide q)‖ₑ
  let w (q : ℝ × (ℝ × Plane)) : ℝ≥0∞ := ‖Z (c.slide q)‖ₑ
  let ρ (q : ℝ × (ℝ × Plane)) : ℝ≥0∞ := ENNReal.ofReal (c.density (projIcc 0 S hS.le q.1,q.2))
  have hm : Measurable m := c.pull_measurable (f := fun p => ‖M p‖ₑ) hM
  have hw : Measurable w := c.pull_measurable (f := fun p => ‖Z p‖ₑ) hZ
  have hρ : Measurable ρ := (c.density_measurable h).ennreal_ofReal
  have hρe {t : ℝ} (ht : t ∈ Icc 0 S) (z : ℝ × Plane) :
      ρ (t,z) = ENNReal.ofReal (c.density (t,z)) := by
    change ENNReal.ofReal (c.density (projIcc 0 S hS.le t,z)) = _
    rw [projIcc_of_mem hS.le ht]
  have hbd {t : ℝ} (ht : t ∈ Icc 0 S) (z : ℝ × Plane) :
      1 / (4 * K) ≤ c.density (t,z) ∧ c.density (t,z) ≤ 2 * K :=
    c.density_bounds hK (q := (t,z)) ht (hn _ ht) (hb _ ht)
  have hU (z : ℝ × Plane) : ∀ᵐ t ∂μ, ρ (t,z) ≤ ENNReal.ofReal (2 * K) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (hρe ht z).trans_le (ENNReal.ofReal_le_ofReal (hbd ht z).2)
  have hL (z : ℝ × Plane) : ∀ᵐ t ∂μ, 1 ≤ ENNReal.ofReal (4 * K) * ρ (t,z) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [hρe ht,← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal]
    calc (1:ℝ) = 4 * K * (1 / (4 * K)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbd ht z).1 (by positivity)
  have hQ : c.Q M = mixed volume (Icc 0 S) ⊤ 2 m := mixed_congr measurableSet_Icc fun t ht z => by
    change _ = ‖M (c.slide (t,z))‖ₑ
    rw [c.slide_eq (q := (t,z)) ht]
  have hR : c.R Z ^ 2 = ∫⁻ z, essSup (fun t => w (t,z)) μ ^ 2 := by
    have h1 : c.R Z = mixed volume (Icc 0 S) 2 ⊤ w := mixed_congr measurableSet_Icc fun t ht z => by
      change _ = ‖Z (c.slide (t,z))‖ₑ
      rw [c.slide_eq (q := (t,z)) ht]
    rw [h1,mixed_top,square_norm]
    rfl
  have hN : ∀ᵐ z : ℝ × Plane, ∫⁻ t, m (t,z) ^ 2 ∂μ ≤ c.Q M ^ 2 := by
    rw [hQ,mixed,eLpNorm_exponent_top,eLpNormEssSup]
    refine (ENNReal.ae_le_essSup fun z : ℝ × Plane =>
      ‖eLpNorm (fun t => m (t,z)) 2 μ‖ₑ).mono fun z hz => ?_
    refine Eq.trans_le ?_ (pow_le_pow_left' hz 2)
    rw [enorm_eq_self,square_norm]
    rfl
  have hV : eLpNorm Z 2 (slabVolume D) ^ 2 = ∫⁻ z, ∫⁻ t, ρ (t,z) * w (t,z) ^ 2 ∂μ := by
    rw [c.square_volume h hZ]
    refine lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    change _ = ρ (t,z) * ‖Z (c.slide (t,z))‖ₑ ^ 2
    rw [hρe ht,c.slide_eq (q := (t,z)) ht]
  refine ⟨root_le (by positivity) ?_,root_le (by positivity) ?_,root_le (by positivity) ?_⟩
  · rw [hV,hR]
    have hs : μ univ = ENNReal.ofReal S := by
      rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    refine (time_sup hU).trans_eq ?_
    rw [lintegral_const_mul _ ((essSup_measurable hw).pow_const 2),hs,
      ← ENNReal.ofReal_mul (by positivity)]
  · have hMZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖‖M p‖ₑ * ‖Z p‖ₑ‖ₑ) := hM.mul hZ
    rw [c.square_volume h hMZ,mul_pow,hR,← mul_assoc]
    refine Eq.trans_le ?_ (product_sup (ρ := ρ) hU hm hw hN)
    refine lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    change _ = ρ (t,z) * (‖M (c.slide (t,z))‖ₑ * ‖Z (c.slide (t,z))‖ₑ) ^ 2
    rw [hρe ht,c.slide_eq (q := (t,z)) ht,enorm_eq_self]
  · rw [mul_pow,hV,← mul_assoc]
    refine Eq.trans_le ?_ (product_one hL hm hw hρ hN)
    rw [LabelChart.one,mixed,square_norm]
    refine lintegral_congr fun z => ?_
    rw [enorm_eq_self,eLpNorm_one_eq_lintegral_enorm]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    change _ = ‖M (c.slide (t,z))‖ₑ * ‖Z (c.slide (t,z))‖ₑ
    rw [c.slide_eq (q := (t,z)) ht,enorm_eq_self]

end Curvature.Aggregation.CapInputs.LabelChart
