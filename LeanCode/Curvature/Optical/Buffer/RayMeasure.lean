import Curvature.Optical.Buffer.CapFamilies
import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.Buffer.StartMeasure

/-!
# Volume and area in the centre chart

Lemma `st:fd136-5:ray-measure`. In the label coordinates `(v,y)` at the centre the section area is
`j dy`, the label measure is `j(0,v,y) dv dy` and by coarea the slice volume is `b j(t,v,y) dv dy`.
The pulled back spacetime volume has density `n b j(t) / j(0)` against `dt dz`, which is at least
one 32nd of the lower bound of `b`. Tonelli's theorem and the Cauchy–Schwarz inequality in time
give the estimates.
-/

open Function MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_norm)
open PhaseSlab (sliceVolume sectionArea slabVolume)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The lower bound `b_- = 1 - κ₀/2` of the null lapse, with `κ₀ = 1/64`. -/
def bMinus : ℝ := 1 - (1/64)/2

/-- The upper bound `b_+ = 1 + κ₀/2` of the null lapse, with `κ₀ = 1/64`. -/
def bPlus : ℝ := 1 + (1/64)/2

theorem bMinus_pos : 0 < bMinus := by unfold bMinus; norm_num

section Square

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- The square of the `L²` norm of an extended nonnegative function. -/
theorem lintegral_sq (F : Y → ℝ≥0∞) : eLpNorm F 2 μ ^ 2 = ∫⁻ y, F y ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_two,← ENNReal.rpow_mul]
  have h : (1 / (2:ℝ≥0∞).toReal) * (2:ℝ) = 1 := by norm_num
  rw [h,ENNReal.rpow_one]
  refine lintegral_congr fun y => ?_
  rw [enorm_eq_self,ENNReal.toReal_ofNat,ENNReal.rpow_two]

theorem norm_of_sq {x y : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 ≤ ENNReal.ofReal c * y ^ 2) :
    x ≤ ENNReal.ofReal √c * y := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h.trans_eq ?_)
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg c),Real.sq_sqrt hc]

end Square

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (ν : Sphere)

/-- The label space `Z_ν = {(v,x₀) : u_ν(0,x₀) = v}` of the centre rays. -/
def rayLabels : Set (ℝ × Space) := {z | B.u (0,z.2,ν) = z.1}

/-- The measure `dz = dv dA_{0,v,ν}(x₀)`, as a measure on `ℝ × ℝ³` carried by `Z_ν`. -/
def rayMeasure : Measure (ℝ × Space) :=
  ((sliceVolume B.slab 0).withDensity fun x => ENNReal.ofReal (B.b (0,x) ν)⁻¹).map
    fun x => (B.u (0,x,ν),x)

/-- The map `Ψ_ν(t,v,x₀) = (t,Φ_{t,ν}⁻¹(Φ_{0,ν}(x₀)))`. -/
def rayPoint (x₀ : Space) (t : ℝ) : ℝ × Space := (t,B.X ν (t,Ψ B.u 0 ν x₀))

/-- The norm `L^q_z L^r_t` along the centre rays of a field of length `F`. -/
def rayMixed (q r : ℝ≥0∞) (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun z : ℝ × Space =>
    eLpNorm (fun t => F (B.rayPoint ν z.2 t)) r (volume.restrict (Icc 0 S))) q (B.rayMeasure ν)

/-- The norm `Q^area_ν = L^∞_z L²_t` of a field of length `F`. -/
def areaQ (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := B.rayMixed ν ⊤ 2 F

/-- The norm `L²_z L^∞_t` of a field of length `F`. -/
def rayNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := B.rayMixed ν 2 ⊤ F

/-- The norm `L²_z L¹_t` of a field of length `F`. -/
def srcNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := B.rayMixed ν 2 1 F

/-- The norm in `L²(dV)`, `dV = n dt dμ_t`, of a field of length `F`. -/
def volNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := eLpNorm F 2 (slabVolume B.slab)

variable {B ν}

theorem slice_u_continuous {t : ℝ} (ht : t ∈ Icc 0 S) : Continuous fun x : Space => B.u (t,x,ν) :=
  (PhaseSlab.slice_smooth B.phase (mem_univ ν) ht).continuous

theorem slice_b_continuous {t : ℝ} (ht : t ∈ Icc 0 S) : Continuous fun x : Space => B.b (t,x) ν :=
  (PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab PhaseSlab.joint_b
    (mem_univ ν))).comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht,mem_univ x⟩

theorem inverse_b_measurable :
    Measurable fun x : Space => ENNReal.ofReal (B.b (0,x) ν)⁻¹ := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  exact ((slice_b_continuous h0).inv₀ fun x =>
    (B.phase.b_pos (p := (0,x)) h0 (mem_univ ν)).ne').measurable.ennreal_ofReal

theorem lintegral_initial {H : ℝ × Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂B.rayMeasure ν =
      ∫⁻ x, ENNReal.ofReal (B.b (0,x) ν)⁻¹ * H (B.u (0,x,ν),x) ∂sliceVolume B.slab 0 := by
  have hu := (slice_u_continuous (B := B) (ν := ν) (left_mem_Icc.mpr B.pos.le)).measurable
  rw [rayMeasure,lintegral_map hH (hu.prodMk measurable_id')]
  exact lintegral_withDensity_eq_lintegral_mul _ inverse_b_measurable
    (hH.comp (hu.prodMk measurable_id'))

/-- The measure dz integrates the initial section area followed by Lebesgue measure dv. -/
theorem lintegral_rayMeasure {H : ℝ × Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂B.rayMeasure ν = ∫⁻ v, ∫⁻ x, H (v,x) ∂sectionArea B.phase 0 v ν := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hu := (slice_u_continuous (B := B) (ν := ν) h0).measurable
  have hm : Measurable fun x : Space => H (B.u (0,x,ν),x) := hH.comp (hu.prodMk measurable_id')
  rw [lintegral_initial hH,PhaseSlab.coarea_slice B.phase h0 (mem_univ ν)
    (f := fun x => ENNReal.ofReal (B.b (0,x) ν)⁻¹ * H (B.u (0,x,ν),x))
    (inverse_b_measurable.mul hm)]
  refine lintegral_congr fun v => lintegral_congr_ae ?_
  have hs : ∀ᵐ x ∂sectionArea B.phase 0 v ν, x ∈ PhaseSlab.cut B.phase 0 v ν :=
    PhaseSlab.sectionArea_compl B.phase 0 v ν
  filter_upwards [hs] with x hx
  have h1 : B.u (0,x,ν) = v := hx
  have h2 : 0 < B.b (0,x) ν := B.phase.b_pos (p := (0,x)) h0 (mem_univ ν)
  rw [h1,mul_right_comm,← ENNReal.ofReal_mul (inv_pos.mpr h2).le,
    inv_mul_cancel₀ h2.ne',ENNReal.ofReal_one,one_mul]

/-- The measure dz is carried by the closed set `Z_ν`. -/
theorem rayMeasure_compl : IsClosed (B.rayLabels ν) ∧ B.rayMeasure ν (B.rayLabels ν)ᶜ = 0 := by
  have hu := slice_u_continuous (B := B) (ν := ν) (left_mem_Icc.mpr B.pos.le)
  have hc : IsClosed (B.rayLabels ν) := isClosed_eq (hu.comp continuous_snd) continuous_fst
  refine ⟨hc,?_⟩
  rw [rayMeasure,Measure.map_apply (hu.measurable.prodMk measurable_id') hc.measurableSet.compl]
  refine measure_mono_null (t := ∅) (fun x hx => hx ?_) measure_empty
  exact (rfl : B.u (0,x,ν) = B.u (0,x,ν))

/-- The initial slice volume is `dμ₀ = b_{0,ν} dz`. -/
theorem initial_volume : (sliceVolume B.slab 0).map (fun x => (B.u (0,x,ν),x)) =
    (B.rayMeasure ν).withDensity fun z => ENNReal.ofReal (B.b (0,z.2) ν) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hu := (slice_u_continuous (B := B) (ν := ν) h0).measurable
  have hb : Measurable fun z : ℝ × Space => ENNReal.ofReal (B.b (0,z.2) ν) :=
    ((slice_b_continuous h0).comp continuous_snd).measurable.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hu.prodMk measurable_id')]
  refine Eq.trans ?_ ((lintegral_initial (ν := ν) (hb.mul hf)).symm.trans
    (lintegral_withDensity_eq_lintegral_mul _ hb hf).symm)
  refine (lintegral_congr fun x => ?_).symm
  have h2 : 0 < B.b (0,x) ν := B.phase.b_pos (p := (0,x)) h0 (mem_univ ν)
  change _ * (ENNReal.ofReal (B.b (0,x) ν) * f (B.u (0,x,ν),x)) = _
  rw [← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr h2).le,inv_mul_cancel₀ h2.ne',
    ENNReal.ofReal_one,one_mul]

/-- `‖U(0)‖_{L²_z} ≤ b_-^{-1/2}‖U(0)‖_{2,0}`. -/
theorem initial_le (hb : ∀ x, bMinus ≤ B.b (0,x) ν) {G : Space → ℝ≥0∞} (hG : Measurable G) :
    eLpNorm (fun z : ℝ × Space => G z.2) 2 (B.rayMeasure ν) ≤
      ENNReal.ofReal (√bMinus)⁻¹ * eLpNorm G 2 (sliceVolume B.slab 0) := by
  rw [← Real.sqrt_inv]
  refine norm_of_sq (inv_pos.mpr bMinus_pos).le ?_
  rw [lintegral_sq,lintegral_sq,lintegral_initial (H := fun z : ℝ × Space => G z.2 ^ 2)
    ((hG.comp measurable_snd).pow_const 2),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (inv_anti₀ bMinus_pos (hb x))) _

namespace Charts

section Labels

variable {A : ℝ} (h : B.Charts A) (a : AngularBasis ν) {t : ℝ}
include h

/-- Integrals over a slice in the labels. -/
theorem lintegral_labels (ht : t ∈ Icc 0 S) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂sliceVolume B.slab t = ∫⁻ z : ℝ × R₂,
      ENNReal.ofReal (B.b (t,B.chart a (t,z)) ν * B.areaDensity a (t,z)) *
        f (B.chart a (t,z)) := by
  have hb : Measurable fun x : Space => ENNReal.ofReal (B.b (t,x) ν) :=
    (slice_b_continuous ht).measurable.ennreal_ofReal
  have hX := ((h.chart_smooth a).spatial ht).continuous.measurable
  have hj := ((h.areaDensity_smooth a).spatial ht).continuous.measurable
  have hm : Measurable fun z : ℝ × R₂ =>
      ENNReal.ofReal (B.b (t,B.chart a (t,z)) ν * B.areaDensity a (t,z)) * f (B.chart a (t,z)) :=
    (((slice_b_continuous ht).measurable.comp hX).mul hj).ennreal_ofReal.mul (hf.comp hX)
  rw [PhaseSlab.coarea_slice B.phase ht (mem_univ ν) hf,Measure.volume_eq_prod,
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [h.lintegral_section a ht v (f := fun x => f x * ENNReal.ofReal (B.b (t,x) ν)) (hf.mul hb)]
  refine lintegral_congr fun y => ?_
  have h0 : 0 ≤ B.b (t,B.chart a (t,(v,y))) ν := (B.phase.b_pos (p := (t,_)) ht (mem_univ ν)).le
  rw [ENNReal.ofReal_mul h0]
  change _ * (_ * _) = _
  ring

/-- The slice volume is `dμ_t = b_ν j(t,v,y) dv dy`. -/
theorem slice_labels (ht : t ∈ Icc 0 S) : sliceVolume B.slab t =
    ((volume : Measure (ℝ × R₂)).withDensity fun z =>
      ENNReal.ofReal (B.b (t,B.chart a (t,z)) ν * B.areaDensity a (t,z))).map
        fun z => B.chart a (t,z) := by
  have hX := ((h.chart_smooth a).spatial ht).continuous.measurable
  have hj := ((h.areaDensity_smooth a).spatial ht).continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [h.lintegral_labels a ht hf]
  exact (lintegral_push (((slice_b_continuous ht).measurable.comp hX).mul
    hj).ennreal_ofReal.aemeasurable hX.aemeasurable hf).symm

/-- Integrals over the labels of the centre rays in the coordinates `(v,y)`. -/
theorem lintegral_ray {H : ℝ × Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂B.rayMeasure ν = ∫⁻ z : ℝ × R₂,
      ENNReal.ofReal (B.areaDensity a (0,z)) * H (z.1,B.chart a (0,z)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hu := (slice_u_continuous (B := B) (ν := ν) h0).measurable
  rw [lintegral_initial hH,h.lintegral_labels a h0
    (f := fun x => ENNReal.ofReal (B.b (0,x) ν)⁻¹ * H (B.u (0,x,ν),x))
    (inverse_b_measurable.mul (hH.comp (hu.prodMk measurable_id')))]
  refine lintegral_congr fun z => ?_
  have h1 : 0 < B.b (0,B.chart a (0,z)) ν := B.phase.b_pos (p := (0,_)) h0 (mem_univ ν)
  have h2 : B.b (0,B.chart a (0,z)) ν * B.areaDensity a (0,z) * (B.b (0,B.chart a (0,z)) ν)⁻¹ =
      B.areaDensity a (0,z) := by
    rw [mul_right_comm,mul_inv_cancel₀ h1.ne',one_mul]
  have h3 : 0 ≤ B.areaDensity a (0,z) := Real.sqrt_nonneg _
  change _ * (_ * H (B.u (0,B.chart a (0,z),ν),B.chart a (0,z))) = _
  rw [h.u_chart a h0 z,← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg h1.le h3),h2]

/-- The label measure is `dz = j(0,v,y) dv dy`. -/
theorem ray_labels : B.rayMeasure ν = ((volume : Measure (ℝ × R₂)).withDensity fun z =>
    ENNReal.ofReal (B.areaDensity a (0,z))).map fun z => (z.1,B.chart a (0,z)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hX := ((h.chart_smooth a).spatial h0).continuous.measurable
  have hj := ((h.areaDensity_smooth a).spatial h0).continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [h.lintegral_ray a hf]
  exact (lintegral_push hj.ennreal_ofReal.aemeasurable (measurable_fst.prodMk hX).aemeasurable
    hf).symm

/-- The coordinates `(v,y)` at time zero parametrize `Z_ν`. -/
theorem rayLabels_eq : B.rayLabels ν = range fun z : ℝ × R₂ => (z.1,B.chart a (0,z)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  refine Subset.antisymm (fun z hz => ?_) (range_subset_iff.mpr fun z => h.u_chart a h0 z)
  have h1 : B.chart a (0,(label a).symm (Ψ B.u 0 ν z.2)) = z.2 :=
    NormalizedPhase.cut_labels a (h.slices ν) h0 z.2
  refine ⟨(label a).symm (Ψ B.u 0 ν z.2),Prod.ext ?_ h1⟩
  have h2 := h.u_chart a h0 ((label a).symm (Ψ B.u 0 ν z.2))
  rw [h1] at h2
  exact h2.symm.trans hz

/-- The chart inverse at time t is `Ψ_ν(t,v,x₀)`, where `(v,x₀)` has the coordinates `(v,y)`. -/
theorem rayPoint_chart (t : ℝ) (z : ℝ × R₂) :
    B.rayPoint ν (B.chart a (0,z)) t = (t,B.chart a (t,z)) := by
  have h1 : Ψ B.u 0 ν (B.chart a (0,z)) = label a z :=
    h.right ν (left_mem_Icc.mpr B.pos.le) (label a z)
  rw [rayPoint,h1]
  rfl

/-- At fixed `(v,y)` the velocity is `nL_ν`, up to both caps. -/
theorem label_velocity (ht : t ∈ Icc 0 S) (z : ℝ × R₂) :
    HasDerivWithinAt (fun s => (s,B.chart a (s,z)))
      (B.slab.n (t,B.chart a (t,z)) • B.phase.L (t,B.chart a (t,z)) ν) (Icc 0 S) t :=
  (h.optical_rays ν).2.2.2.2 t ht (label a z)

omit a in
/-- The rays start at `(0,x₀)`, keep both labels and are integral curves of `nL_ν`. -/
theorem rayPoint_spec (x₀ : Space) : B.rayPoint ν x₀ 0 = (0,x₀) ∧
    (∀ t ∈ Icc 0 S, Ψ B.u t ν (B.rayPoint ν x₀ t).2 = Ψ B.u 0 ν x₀) ∧
    ∀ t ∈ Icc 0 S, HasDerivWithinAt (B.rayPoint ν x₀)
      (B.slab.n (B.rayPoint ν x₀ t) • B.phase.L (B.rayPoint ν x₀ t) ν) (Icc 0 S) t :=
  ⟨Prod.ext rfl (h.left ν (left_mem_Icc.mpr B.pos.le) x₀),fun _ ht => h.right ν ht _,
    fun t ht => (h.optical_rays ν).2.2.2.2 t ht (Ψ B.u 0 ν x₀)⟩

omit a in
theorem ray_continuous :
    Continuous fun q : ℝ × Space => B.rayPoint ν q.2 (projIcc 0 S B.pos.le q.1) := by
  have h1 : Continuous fun x : Space => Ψ B.u 0 ν x :=
    (h.optical_contDiffOn ν).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun x => ⟨left_mem_Icc.mpr B.pos.le,mem_univ x⟩
  have h2 : Continuous fun q : ℝ × Space => (projIcc 0 S B.pos.le q.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  exact h2.prodMk ((h.X_contDiffOn ν).continuousOn.comp_continuous
    (h2.prodMk (h1.comp continuous_snd)) fun q => ⟨(projIcc 0 S B.pos.le q.1).2,mem_univ _⟩)

omit a in
theorem ray_aemeasurable {F : ℝ × Space → ℝ≥0∞} (hF : Measurable F) (x₀ : Space) :
    AEMeasurable (fun t => F (B.rayPoint ν x₀ t)) (volume.restrict (Icc 0 S)) := by
  refine ⟨fun t => F (B.rayPoint ν x₀ (projIcc 0 S B.pos.le t)),
    hF.comp (h.ray_continuous.measurable.comp (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [projIcc_of_mem B.pos.le ht]

omit a h in
theorem ray_square (F : ℝ × Space → ℝ≥0∞) (x₀ : Space) :
    eLpNorm (fun t => F (B.rayPoint ν x₀ t)) 2 (volume.restrict (Icc 0 S)) ^ 2 =
      ∫⁻ t in Icc 0 S, F (B.rayPoint ν x₀ (projIcc 0 S B.pos.le t)) ^ 2 := by
  rw [lintegral_sq]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [projIcc_of_mem B.pos.le ht]

omit a in
theorem ray_measurable {F : ℝ × Space → ℝ≥0∞} (hF : Measurable F) : Measurable fun x₀ : Space =>
    eLpNorm (fun t => F (B.rayPoint ν x₀ t)) 2 (volume.restrict (Icc 0 S)) ^ 2 := by
  simp only [ray_square]
  exact ((hF.comp h.ray_continuous.measurable).pow_const 2).lintegral_prod_left'

/-- Tonelli's theorem for the squares along the centre rays. -/
theorem ray_sq {F : ℝ × Space → ℝ≥0∞} (hF : Measurable F) :
    B.rayMixed ν 2 2 F ^ 2 = ∫⁻ t in Icc 0 S, ∫⁻ z : ℝ × R₂,
      ENNReal.ofReal (B.areaDensity a (0,z)) * F (t,B.chart a (t,z)) ^ 2 := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hX := ((h.chart_smooth a).spatial h0).continuous.measurable
  have hj := ((h.areaDensity_smooth a).spatial h0).continuous.measurable.ennreal_ofReal
  have hG : Measurable fun q : ℝ × Space =>
      F (B.rayPoint ν q.2 (projIcc 0 S B.pos.le q.1)) ^ 2 :=
    (hF.comp h.ray_continuous.measurable).pow_const 2
  have hK : Measurable (uncurry fun (t : ℝ) (z : ℝ × R₂) => ENNReal.ofReal (B.areaDensity a (0,z)) *
      F (B.rayPoint ν (B.chart a (0,z)) (projIcc 0 S B.pos.le t)) ^ 2) :=
    (hj.comp measurable_snd).mul (hG.comp (measurable_fst.prodMk (hX.comp measurable_snd)))
  rw [rayMixed,lintegral_sq,h.lintegral_ray a (H := fun z : ℝ × Space =>
    eLpNorm (fun t => F (B.rayPoint ν z.2 t)) 2 (volume.restrict (Icc 0 S)) ^ 2)
      ((h.ray_measurable hF).comp measurable_snd)]
  calc _ = ∫⁻ z : ℝ × R₂, ∫⁻ t in Icc 0 S, ENNReal.ofReal (B.areaDensity a (0,z)) *
          F (B.rayPoint ν (B.chart a (0,z)) (projIcc 0 S B.pos.le t)) ^ 2 := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul _ (f := fun t => F (B.rayPoint ν (B.chart a (0,z))
          (projIcc 0 S B.pos.le t)) ^ 2) (hG.comp (measurable_id.prodMk measurable_const))]
        exact congrArg _ (ray_square F (B.chart a (0,z)))
    _ = ∫⁻ t in Icc 0 S, ∫⁻ z : ℝ × R₂, ENNReal.ofReal (B.areaDensity a (0,z)) *
          F (B.rayPoint ν (B.chart a (0,z)) (projIcc 0 S B.pos.le t)) ^ 2 :=
        (lintegral_lintegral_swap hK.aemeasurable).symm
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun z => ?_
        rw [projIcc_of_mem B.pos.le ht,h.rayPoint_chart a t]

omit a in
/-- Cauchy–Schwarz in time against the norm `Q^area_ν`. -/
theorem src_mul_le {P F : ℝ × Space → ℝ≥0∞} (hP : Measurable P) (hF : Measurable F) :
    B.srcNorm ν (fun p => P p * F p) ≤ B.areaQ ν P * B.rayMixed ν 2 2 F := by
  have h1 (x₀ : Space) : eLpNorm (fun t => P (B.rayPoint ν x₀ t) * F (B.rayPoint ν x₀ t)) 1
      (volume.restrict (Icc 0 S)) ≤
        eLpNorm (fun t => P (B.rayPoint ν x₀ t)) 2 (volume.restrict (Icc 0 S)) *
          eLpNorm (fun t => F (B.rayPoint ν x₀ t)) 2 (volume.restrict (Icc 0 S)) := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc 0 S))
      Real.HolderConjugate.two_two (h.ray_aemeasurable hP x₀) (h.ray_aemeasurable hF x₀)
  have h2 : ∀ᵐ z ∂B.rayMeasure ν, eLpNorm (fun t => P (B.rayPoint ν z.2 t)) 2
      (volume.restrict (Icc 0 S)) ≤ B.areaQ ν P := by
    rw [areaQ,rayMixed,eLpNorm_exponent_top]
    exact enorm_ae_le_eLpNormEssSup (fun z : ℝ × Space => eLpNorm
      (fun t => P (B.rayPoint ν z.2 t)) 2 (volume.restrict (Icc 0 S))) (B.rayMeasure ν)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [mul_pow,srcNorm,rayMixed,lintegral_sq,rayMixed,lintegral_sq,
    ← lintegral_const_mul _ (f := fun z : ℝ × Space => eLpNorm (fun t =>
      F (B.rayPoint ν z.2 t)) 2 (volume.restrict (Icc 0 S)) ^ 2)
        ((h.ray_measurable hF).comp measurable_snd)]
  refine lintegral_mono_ae ?_
  filter_upwards [h2] with z hz
  rw [← mul_pow]
  exact pow_le_pow_left' ((h1 z.2).trans (mul_le_mul_left hz _)) 2

omit a h in
theorem areaQ_one : B.areaQ ν (fun _ => 1) ≤ 1 := by
  rw [areaQ,rayMixed,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun z => ?_)
  change eLpNorm (fun _ => (1:ℝ≥0∞)) 2 (volume.restrict (Icc 0 S)) ≤ 1
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [lintegral_sq,one_pow,setLIntegral_const,one_mul,Real.volume_Icc,sub_zero]
  exact (ENNReal.ofReal_le_ofReal B.S_le).trans_eq ENNReal.ofReal_one

omit a in
theorem src_le_two {F : ℝ × Space → ℝ≥0∞} (hF : Measurable F) :
    B.srcNorm ν F ≤ B.rayMixed ν 2 2 F := by
  have h1 := h.src_mul_le (ν := ν) (P := fun _ => 1) measurable_const hF
  simp only [one_mul] at h1
  exact h1.trans ((mul_le_mul_left areaQ_one _).trans_eq (one_mul _))

end Labels

section Estimates

variable (h : B.Charts 2) {t : ℝ}
include h

/-- The slice metric in the labels `(v,y)` lies between `I/4` and `4I`. -/
theorem label_metric (a : AngularBasis ν) (ht : t ∈ Icc 0 S) (z w : ℝ × R₂) :
    1/4 * (w.1^2 + ‖w.2‖^2) ≤ B.labelForm a (t,z) w w ∧
      B.labelForm a (t,z) w w ≤ 4 * (w.1^2 + ‖w.2‖^2) := by
  have h1 := h.labelForm_bounds a ht z w
  rw [label_norm] at h1
  norm_num at h1 ⊢
  exact h1

/-- `1/4 ≤ j ≤ 4`. -/
theorem label_area (a : AngularBasis ν) (ht : t ∈ Icc 0 S) (z : ℝ × R₂) :
    B.areaDensity a (t,z) ∈ Icc (1/4 : ℝ) 4 := by
  have h1 := (h.areaDensity_bounds a ht z).2
  norm_num at h1 ⊢
  exact h1

variable (hb : ∀ t ∈ Icc 0 S, ∀ x, bMinus ≤ B.b (t,x) ν)
include hb

/-- `‖U∘Ψ_ν‖_{L²_zL²_t} ≤ C_vol‖U‖_vol` with `C_vol = √(32/b_-)`. -/
theorem two_le_volume {F : ℝ × Space → ℝ≥0∞} (hF : Measurable F) :
    B.rayMixed ν 2 2 F ≤ ENNReal.ofReal √(32/bMinus) * B.volNorm F := by
  let a : AngularBasis ν := PhaseSlab.planeBasis ν
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hc : 0 ≤ 32/bMinus := (div_pos (by norm_num) bMinus_pos).le
  refine norm_of_sq hc ?_
  rw [h.ray_sq a hF,volNorm,lintegral_sq,PhaseSlab.lintegral_slabVolume B.slab (hF.pow_const 2),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hf : Measurable fun x : Space => F (t,x) ^ 2 := (hF.comp measurable_prodMk_left).pow_const 2
  calc _ ≤ ∫⁻ z : ℝ × R₂, ENNReal.ofReal (32/bMinus * (1/2)) *
          (ENNReal.ofReal (B.b (t,B.chart a (t,z)) ν * B.areaDensity a (t,z)) *
            F (t,B.chart a (t,z)) ^ 2) := by
        refine lintegral_mono fun z => ?_
        rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hc (by norm_num))]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 := (h.label_area a h0 z).2
        have h2 := (h.label_area a ht z).1
        have h3 := hb t ht (B.chart a (t,z))
        have h4 : bMinus * (1/4) ≤ B.b (t,B.chart a (t,z)) ν * B.areaDensity a (t,z) :=
          mul_le_mul h3 h2 (by norm_num) (bMinus_pos.le.trans h3)
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 1/2))
        have h6 : 32/bMinus * (1/2) * (bMinus * (1/4)) = 4 := by
          have := bMinus_pos.ne'
          field_simp
          norm_num
        exact h1.trans (h6.ge.trans h5)
    _ = ENNReal.ofReal (32/bMinus) * ∫⁻ x, ENNReal.ofReal (1/2) * F (t,x) ^ 2
          ∂sliceVolume B.slab t := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hc,mul_assoc,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h.lintegral_labels a ht hf]
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono fun x => ?_) _
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (B.lapse t ht x).1) _

end Estimates
end Charts

theorem rayMixed_congr {F G : ℝ × Space → ℝ≥0∞} (he : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → F p = G p)
    (q r : ℝ≥0∞) : B.rayMixed ν q r F = B.rayMixed ν q r G := by
  refine congrArg (eLpNorm · q (B.rayMeasure ν)) (funext fun z => eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using he _ ht

theorem volNorm_congr {F G : ℝ × Space → ℝ≥0∞} (he : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → F p = G p) :
    B.volNorm F = B.volNorm G := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [PhaseSlab.slabVolume_carrier (D := B.slab)] with p hp using he p hp

/-- The estimates of Lemma `st:fd136-5:ray-measure` for the lengths `F = |U|` and `|P|` of Borel
fields on the closed slab, in extended norms. -/
theorem Charts.ray_estimates (h : B.Charts 2) (hb : ∀ t ∈ Icc 0 S, ∀ x, bMinus ≤ B.b (t,x) ν)
    {P F : ℝ × Space → ℝ≥0∞} (hP : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict P))
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    B.srcNorm ν F ≤ B.rayMixed ν 2 2 F ∧
      B.rayMixed ν 2 2 F ≤ ENNReal.ofReal √(32/bMinus) * B.volNorm F ∧
      B.srcNorm ν (fun p => P p * F p) ≤
        ENNReal.ofReal √(32/bMinus) * B.areaQ ν P * B.volNorm F := by
  obtain ⟨P',hP',eP,-⟩ := slab_extension B hP
  obtain ⟨F',hF',eF,-⟩ := slab_extension B hF
  have h1 : B.srcNorm ν F' = B.srcNorm ν F := rayMixed_congr eF 2 1
  have h2 : B.rayMixed ν 2 2 F' = B.rayMixed ν 2 2 F := rayMixed_congr eF 2 2
  have h3 : B.volNorm F' = B.volNorm F := volNorm_congr eF
  have h4 : B.areaQ ν P' = B.areaQ ν P := rayMixed_congr eP ⊤ 2
  have h5 : B.srcNorm ν (fun p => P' p * F' p) = B.srcNorm ν (fun p => P p * F p) :=
    rayMixed_congr (fun p hp => congrArg₂ _ (eP p hp) (eF p hp)) 2 1
  have h6 := h.two_le_volume hb hF'
  refine ⟨h1 ▸ h2 ▸ h.src_le_two hF',h2 ▸ h3 ▸ h6,?_⟩
  rw [← h5,← h4,← h3]
  refine (h.src_mul_le hP' hF').trans ((mul_le_mul_right h6 _).trans_eq ?_)
  ring

end BufferSlab

/-- The label measure and the mixed norms of a prefix cap are those of its buffer slab. -/
theorem AngularCap.ray_agree {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {F : CapChoices}
    {S h η I₀ cs : ℝ} {j : ℕ} (D : AngularCap P F S h η I₀ cs j) (ν : Sphere) :
    D.rayMeasure ν = D.toBufferSlab.rayMeasure ν ∧
      ∀ {V : Type*} [NormedAddCommGroup V] (q r : ℝ≥0∞) (H : ℝ × Space → V),
        D.mixed ν q r H = D.toBufferSlab.rayMixed ν q r fun p => ‖H p‖ₑ :=
  ⟨rfl,fun q _ H => congrArg (eLpNorm · q (D.rayMeasure ν)) (funext fun z =>
    (eLpNorm_enorm fun t => H (D.rayPoint ν z.2 t)).symm)⟩

end Curvature.Optical.Buffer
