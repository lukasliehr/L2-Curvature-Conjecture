import Curvature.Optical.Buffer.ShiftIntegral

/-!
# Starting points with an averaging parameter

For `st:a19-half-sector:scalar`. The starting points in K at a level v of `u_ω` are described by the
time and the planar labels, with the product measure `dt dy`, and an averaging parameter
`0 ≤ r ≤ h²` is added. The integrals along the displacement of `st:sector:shift`, and those over
sheared points of one section, are bounded by the suprema over the faces.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Metric (closedBall)
open NormalizedPhase (AngularBasis)
open PhaseSlab (sectionArea face)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Time

variable {S : ℝ}

/-- The time measure on the interval `[0,S]`. -/
def slabTime (S : ℝ) : Measure (Icc (0:ℝ) S) := (volume : Measure ℝ).comap Subtype.val

instance : IsFiniteMeasure (slabTime S) := ⟨by
  rw [slabTime,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  exact (measure_mono (image_subset_iff.mpr fun x _ => x.2)).trans_lt
    (isCompact_Icc (a := (0:ℝ)) (b := S)).measure_lt_top⟩

theorem lintegral_slabTime (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t.val ∂slabTime S = ∫⁻ t in Icc 0 S, f t :=
  lintegral_subtype_comap measurableSet_Icc f

/-- Tonelli's theorem on a set of pairs with a time in `[0,S]`. -/
theorem lintegral_start {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {E : ℝ → Set Y}
    (hE : MeasurableSet {q : Icc (0:ℝ) S × Y | q.2 ∈ E q.1.val}) {Φ : ℝ → Y → ℝ≥0∞}
    (hΦ : Measurable fun q : Icc (0:ℝ) S × Y => Φ q.1.val q.2) :
    ∫⁻ q in {q : Icc (0:ℝ) S × Y | q.2 ∈ E q.1.val}, Φ q.1.val q.2 ∂(slabTime S).prod μ =
      ∫⁻ t in Icc 0 S, ∫⁻ y in E t, Φ t y ∂μ := by
  rw [← lintegral_indicator hE,lintegral_prod _ (hΦ.indicator hE).aemeasurable,
    ← lintegral_slabTime]
  refine lintegral_congr fun t => Eq.trans ?_ (lintegral_indicator
    (measurable_prodMk_left hE : MeasurableSet (E t.val)) fun y => Φ t.val y)
  rfl

end Time

variable {S Λ : ℝ} {B : BufferSlab S Λ} {θ : Sphere} {a : AngularBasis θ}

/-- The target chart along continuous labels. -/
theorem targetChart_continuous (hB : B.Charts 2) {X : Type*} [TopologicalSpace X]
    {τ : X → Icc (0:ℝ) S} {p y z : X → ℝ} (hτ : Continuous τ) (hp : Continuous p)
    (hy : Continuous y) (hz : Continuous z) :
    Continuous fun x => B.targetChart a (τ x).val (p x) (y x) (z x) := by
  have h1 : (fun x => B.targetChart a (τ x).val (p x) (y x) (z x)) =
      fun x => B.chart a ((τ x).val,splitLabel ((p x,y x),z x)) := funext fun x => by
    rw [splitLabel_apply]
    rfl
  rw [h1]
  exact (hB.chart_smooth a).smooth.continuousOn.comp_continuous
    ((continuous_subtype_val.comp hτ).prodMk
      (splitLabel.continuous.comp ((hp.prodMk hy).prodMk hz)))
    fun x => ⟨(τ x).2,mem_univ _⟩

theorem Displacement.continuous_label {α : Sphere} {h : ℝ} {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement B a α h Z) {X : Type*} [TopologicalSpace X] {τ : X → Icc (0:ℝ) S}
    {p y z r : X → ℝ} (hτ : Continuous τ) (hp : Continuous p) (hy : Continuous y)
    (hz : Continuous z) (hr : Continuous r) :
    Continuous fun x => Z (τ x).val (p x) (y x) (z x) (r x) :=
  D.smooth.smooth.continuousOn.comp_continuous ((continuous_subtype_val.comp hτ).prodMk
    (hp.prodMk (hy.prodMk (hz.prodMk hr)))) fun x => ⟨(τ x).2,mem_univ _⟩

/-- The endpoint `x_h(r)` for the time, the planar labels and the averaging parameter. -/
def shiftEnd (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ) (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (v : ℝ) (z : (Icc (0:ℝ) S × R₂) × ℝ) : Space :=
  B.targetChart a z.1.1.val (v+z.2) (z.1.2 0) (Z z.1.1.val v (z.1.2 0) (z.1.2 1) z.2)

theorem coord_continuous (i : Fin 2) : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => z.1.2 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_fst)

theorem time_continuous : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => z.1.1 :=
  continuous_fst.comp continuous_fst

theorem Displacement.end_continuous {α : Sphere} {h : ℝ} {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement B a α h Z) (hB : B.Charts 2) (v : ℝ) : Continuous (shiftEnd B a Z v) :=
  targetChart_continuous hB time_continuous (continuous_const.add continuous_snd)
    (coord_continuous 0) (D.continuous_label time_continuous continuous_const
      (coord_continuous 0) (coord_continuous 1) continuous_snd)

namespace BufferInput

variable {I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) (a) (v : ℝ)

/-- The starting points in K at the level v, with the measure `dt dy`. -/
def start : Measure (Icc (0:ℝ) S × R₂) :=
  ((slabTime S).prod volume).restrict
    {q | q.2 ∈ {y : R₂ | Q.chart a (q.1.val,(v,y)) ∈ closedBall (0:Space) (3*R)}}

instance : SigmaFinite (Q.start a v) := by
  unfold start
  infer_instance

variable {a}

theorem start_measurable :
    MeasurableSet {q : Icc (0:ℝ) S × R₂ | q.2 ∈
      {y : R₂ | Q.chart a (q.1.val,(v,y)) ∈ closedBall (0:Space) (3*R)}} := by
  refine (Metric.isClosed_closedBall.preimage (?_ : Continuous fun q : Icc (0:ℝ) S × R₂ =>
    Q.chart a (q.1.val,(v,q.2)))).measurableSet
  exact (Q.charts.chart_smooth a).smooth.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
    fun q => ⟨q.1.2,mem_univ _⟩

section Shift

variable {ν : Sphere} (H : ShortPair θ ν) {h : ℝ} (hh : 0 < h) {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement Q.toBufferSlab a (H.arc h) h Z) {s : ℝ} (hs : s ∈ Icc 0 h)
include hh D hs

/-- The displacement estimate for the averaged starting points. -/
theorem start_shift {G : ℝ × Space → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z)
        ∂(Q.start a v).prod (volume.restrict (Icc 0 (h^2))) ≤
      ENNReal.ofReal (4096 * shiftWidth Λ I₀ R * h) *
        ⨆ w, ∫⁻ p, G p ∂face Q.phase w (H.arc s) := by
  have h1 : Continuous fun z => (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) :=
    (continuous_subtype_val.comp time_continuous).prodMk (D.end_continuous Q.charts v)
  have h2 := hG.comp h1.measurable
  refine (lintegral_prod _ h2.aemeasurable).trans_le ?_
  have h3 : Measurable fun q : Icc (0:ℝ) S × R₂ => ∫⁻ r in Icc 0 (h^2),
      G (q.1.val,Q.targetChart a q.1.val (v+r) (q.2 0) (Z q.1.val v (q.2 0) (q.2 1) r)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Icc 0 (h^2))) h2
  have h4 := lintegral_start (μ := (volume : Measure R₂))
    (E := fun t => {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)})
    (Φ := fun t y => ∫⁻ r in Icc 0 (h^2), G (t,Q.targetChart a t (v+r) (y 0)
      (Z t v (y 0) (y 1) r))) (Q.start_measurable v) h3
  exact h4.trans_le (Q.shift_time H hh D hs v hG)

end Shift

/-- Points on the sections of ω at the levels `v+r` with a sheared second label. -/
theorem start_section {b : ℝ} (hb : 0 ≤ b) {ζ ζ' : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => ζ z.1.1.val z.2 (z.1.2 0) (z.1.2 1))
    (hζ : ∀ t ∈ Icc 0 S, ∀ r, Measurable fun q : ℝ × ℝ => ζ t r q.1 q.2)
    (hd : ∀ t ∈ Icc 0 S, ∀ r y z, HasDerivAt (ζ t r y) (ζ' t r y z) z)
    (hm : ∀ t ∈ Icc 0 S, ∀ r y z, 1/128 ≤ ζ' t r y z)
    {G : ℝ × Space → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G (z.1.1.val,Q.targetChart a z.1.1.val (v+z.2) (z.1.2 0)
        (ζ z.1.1.val z.2 (z.1.2 0) (z.1.2 1))) ∂(Q.start a v).prod (volume.restrict (Icc 0 b)) ≤
      ENNReal.ofReal (512 * b) * ⨆ w, ∫⁻ p, G p ∂face Q.phase w θ := by
  have h1 : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => (z.1.1.val,Q.targetChart a z.1.1.val
      (v+z.2) (z.1.2 0) (ζ z.1.1.val z.2 (z.1.2 0) (z.1.2 1))) :=
    (continuous_subtype_val.comp time_continuous).prodMk (targetChart_continuous Q.charts
      time_continuous (continuous_const.add continuous_snd) (coord_continuous 0) hc)
  have h2 := hG.comp h1.measurable
  have h3 : (Q.start a v).prod (volume.restrict (Icc 0 b)) ≤
      ((slabTime S).prod volume).prod (volume.restrict (Icc 0 b)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  refine (lintegral_mono' h3 le_rfl).trans ((lintegral_prod_symm _ h2.aemeasurable).trans_le ?_)
  have h4 (r : ℝ) : ∫⁻ q : Icc (0:ℝ) S × R₂, G (q.1.val,Q.targetChart a q.1.val (v+r) (q.2 0)
      (ζ q.1.val r (q.2 0) (q.2 1))) ∂(slabTime S).prod volume ≤
      512 * ⨆ w, ∫⁻ p, G p ∂face Q.phase w θ := by
    refine (lintegral_prod _
      (h2.comp (measurable_id.prodMk measurable_const)).aemeasurable).trans_le ?_
    refine le_trans ?_ (mul_le_mul_right (le_iSup (fun w => ∫⁻ p, G p ∂face Q.phase w θ) (v+r)) _)
    rw [Q.charts.lintegral_face a (v+r) hG,← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_slabTime]
    refine lintegral_mono fun t => ?_
    have h5 := ((Q.charts.chart_smooth a).spatial t.2).continuous.comp
      (continuous_const (y := v+r).prodMk continuous_id)
    have h6 := lintegral_shear (m := 1/128) (by norm_num) (hζ t.val t.2 r) (hd t.val t.2 r)
      (hm t.val t.2 r) (hG.comp (measurable_prodMk_left (x := t.val)) |>.comp h5.measurable)
    refine h6.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (512:ℝ≥0∞) _ (by norm_num)]
    refine lintegral_mono fun y => ?_
    have h7 := (Q.charts.areaDensity_bounds a t.2 (v+r,y)).2.1
    have h8 : ENNReal.ofReal (1/128)⁻¹ ≤
        512 * ENNReal.ofReal (Q.areaDensity a (t.val,(v+r,y))) := by
      rw [show (512:ℝ≥0∞) = ENNReal.ofReal 512 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num at h7 ⊢; linarith)
    exact (mul_le_mul_left h8 _).trans_eq (mul_assoc _ _ _)
  refine (lintegral_mono h4).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm,← mul_assoc]
  congr 1
  rw [show (512:ℝ≥0∞) = ENNReal.ofReal 512 by norm_num,← ENNReal.ofReal_mul hb]
  congr 1
  ring

end BufferInput

/-- A nonnegative function which is Borel on the slab agrees there with a Borel function, and the
face integrals are unchanged. -/
theorem slab_extension (B : BufferSlab S Λ) {F : ℝ × Space → ℝ≥0∞}
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    ∃ G : ℝ × Space → ℝ≥0∞, Measurable G ∧ (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → G p = F p) ∧
      ∀ w α, ∫⁻ p, G p ∂face B.phase w α = ∫⁻ p, F p ∂face B.phase w α := by
  have h1 : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      (Icc (0:ℝ) S ×ˢ (univ : Set Space)).indicator F p = F p := fun p hp =>
    indicator_of_mem (show p ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space) from ⟨hp,mem_univ _⟩) F
  refine ⟨(Icc (0:ℝ) S ×ˢ (univ : Set Space)).indicator F,
    BufferSlab.indicator_measurable (measurableSet_Icc.prod .univ) subset_rfl hF,h1,fun w α => ?_⟩
  refine lintegral_congr_ae ?_
  filter_upwards [BufferSlab.face_mem (B := B) w α] with p hp
  exact h1 p hp.1

end Curvature.Optical.Buffer
