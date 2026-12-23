import Curvature.Optical.CapProducts.RayData
import Curvature.TransportCap.Physical

/-!
# A ray input as transport data

For Lemma `st:fd136-5:weighted-sources`. The label coordinates `(v,y)` of the optical chart at an
angle are charts of the slices with the phase as first coordinate, transported by `nL`, and the
metric in them lies between `I/4` and `4I`. Hence the slab of a ray input is a slab of transport
data for every sufficiently large comparison constant. The norms along the centre rays with
`dz = j(0) dv dy` and those in the labels with `dv dy` are comparable, since `1/4 ≤ j ≤ 4`.
-/

open Filter Function MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_fst cut_labels)
open TransportCap (Plane RayChart Transport)

section Charts

variable {S Λ : ℝ} {B : BufferSlab S Λ}

/-- The transport direction `-b∇u` of the phase at a fixed angle is its unit normal. -/
theorem direction_phase {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    TransportCap.direction B.slab (B.phase.phase θ) p = B.N p θ :=
  congrArg (fun r : ℝ => -(r • B.phase.gradU p θ))
    (TransportCap.lapse_phase B.phase hp (mem_univ θ))

/-- The label coordinates at the angle `θ` as transported charts of the slices. -/
def rayChart (h : B.Charts 2) {K : ℝ} (hK : 4 ≤ K) (θ : Sphere) :
    RayChart B.slab (B.phase.phase θ) K where
  y t q := ((label (PhaseSlab.planeBasis θ)).symm (Ψ B.u t θ q)).2
  x t z := B.chart (PhaseSlab.planeBasis θ) (t,z)
  smooth_y t ht := contDiff_snd.comp ((label (PhaseSlab.planeBasis θ)).symm.contDiff.comp
    ((h.slices θ).smooth.spatial ht))
  smooth_x t ht := (h.chart_smooth _).spatial ht
  left t ht q := by
    refine Eq.trans (congrArg (fun z => B.chart (PhaseSlab.planeBasis θ) (t,z)) ?_)
      (cut_labels (PhaseSlab.planeBasis θ) (h.slices θ) ht q)
    refine Prod.ext ?_ rfl
    have h1 := label_fst (PhaseSlab.planeBasis θ)
      ((label (PhaseSlab.planeBasis θ)).symm (Ψ B.u t θ q))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1
  level t ht z := h.u_chart _ ht z
  right t ht z := congrArg Prod.snd
    (NormalizedPhase.labels_cut (PhaseSlab.planeBasis θ) (h.slices θ) ht z)
  label t ht z w := by
    obtain ⟨h1,h2⟩ := h.label_metric (PhaseSlab.planeBasis θ) ht z w
    have h3 : 0 ≤ w.1 ^ 2 + ‖w.2‖ ^ 2 := by positivity
    have h4 : K⁻¹ ≤ 1/4 := by
      rw [one_div]
      exact inv_anti₀ four_pos hK
    exact ⟨(mul_le_mul_of_nonneg_right h4 h3).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hK h3)⟩
  face s := (h.chart_smooth (PhaseSlab.planeBasis θ)).smooth.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun _ hp => ⟨hp.1,mem_univ _⟩
  ray z t ht := by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt t
      (h.label_velocity (PhaseSlab.planeBasis θ) ht z)
    rw [direction_phase (p := (t,B.chart (PhaseSlab.planeBasis θ) (t,z))) ht θ]
    exact h1.congr_deriv (congrArg (B.slab.n (t,B.chart (PhaseSlab.planeBasis θ) (t,z)) • ·)
      (zero_add (B.N (t,B.chart (PhaseSlab.planeBasis θ) (t,z)) θ)))

end Charts

section Slab

variable {q : FixedChoices} {S η : ℝ}

/-- The slab of a fixed input as a slab of transport data with a comparison constant `K`. -/
def transport (D : FixedInput q S η) {K : ℝ} (hK : 4 ≤ K) (hΛ : q.Λ ≤ K) : Transport S K where
  toOpticalSlab := D.toOpticalSlab
  height_le := D.S_le
  one_le := by linarith
  maximal := D.maximal
  vacuum := D.vacuum
  n_mem p hp := D.lapse p.1 hp p.2
  b_mem p hp θ := by
    have h := abs_le.mp (D.b_near hp p.2 θ)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  compared p hp w := by
    have h0 : 0 < q.Λ := zero_lt_one.trans_le D.one_le_Λ
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ h0 hΛ) (sq_nonneg _)).trans
      (D.lower p.1 hp p.2 w),(D.upper p.1 hp p.2 w).trans
        (mul_le_mul_of_nonneg_right hΛ (sq_nonneg _))⟩
  chart θ := rayChart D.charts hK θ

end Slab

section Norms

variable {S Λ : ℝ} {B : BufferSlab S Λ} {ν : Sphere}

/-- The measure `j(0,v,y) dv dy` of the labels. -/
def labelMeasure (B : BufferSlab S Λ) (ν : Sphere) : Measure (ℝ × Plane) :=
  volume.withDensity fun z => ENNReal.ofReal (B.areaDensity (PhaseSlab.planeBasis ν) (0,z))

variable (h : B.Charts 2)
include h

/-- The coordinates `(v,y)` of the labels `(v,x₀)` of the centre rays are a Borel embedding. -/
theorem ray_embedding : MeasurableEmbedding fun z : ℝ × Plane =>
    (z.1,B.chart (PhaseSlab.planeBasis ν) (0,z)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  refine Continuous.measurableEmbedding
    (continuous_fst.prodMk ((h.chart_smooth _).spatial h0).continuous) fun z w hzw => ?_
  have h1 := NormalizedPhase.labels_cut (PhaseSlab.planeBasis ν) (h.slices ν) h0 z
  have h2 := NormalizedPhase.labels_cut (PhaseSlab.planeBasis ν) (h.slices ν) h0 w
  rw [← h1,← h2]
  exact congrArg (fun x => (label (PhaseSlab.planeBasis ν)).symm (Ψ B.u 0 ν x))
    (congrArg Prod.snd hzw)

/-- The density `j` lies between `1/4` and `4`. -/
theorem labelMeasure_bounds : (volume : Measure (ℝ × Plane)) ≤ (4:ℝ≥0∞) • labelMeasure B ν ∧
    labelMeasure B ν ≤ (4:ℝ≥0∞) • (volume : Measure (ℝ × Plane)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have h4 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  have hj (z : ℝ × Plane) := h.label_area (PhaseSlab.planeBasis ν) h0 z
  have hm : Measurable fun z : ℝ × Plane =>
      ENNReal.ofReal (B.areaDensity (PhaseSlab.planeBasis ν) (0,z)) :=
    ((h.areaDensity_smooth _).spatial h0).continuous.measurable.ennreal_ofReal
  constructor
  · rw [labelMeasure,← withDensity_smul _ hm]
    refine (withDensity_one (μ := (volume : Measure (ℝ × Plane)))).symm.trans_le
      (withDensity_mono (.of_forall fun z => ?_))
    change 1 ≤ 4 * ENNReal.ofReal _
    rw [h4,← ENNReal.ofReal_mul four_pos.le,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hj z).1])
  · rw [labelMeasure,h4,← withDensity_const]
    exact withDensity_mono (.of_forall fun z => ENNReal.ofReal_le_ofReal (hj z).2)

/-- The mixed norms along the centre rays in the labels `(v,y)`. -/
theorem rayMixed_labels (q r : ℝ≥0∞) (F : ℝ × Space → ℝ≥0∞) : B.rayMixed ν q r F =
    TransportCap.mixed (labelMeasure B ν) (Icc 0 S) q r fun z =>
      F (z.1,B.chart (PhaseSlab.planeBasis ν) (z.1,z.2)) := by
  rw [rayMixed,h.ray_labels (PhaseSlab.planeBasis ν),(ray_embedding h).eLpNorm_map_measure]
  refine congrArg (eLpNorm · q _) (funext fun z => ?_)
  refine congrArg (eLpNorm · r _) (funext fun t => ?_)
  exact congrArg F (h.rayPoint_chart (PhaseSlab.planeBasis ν) t z)

variable {W : Type*} [NormedAddCommGroup W] (H : ℝ × Space → W) {K : ℝ} (hK : 4 ≤ K)

/-- The norms in the labels with respect to `dv dy` and `dz = j(0) dv dy`. -/
theorem label_norms : (rayChart h hK ν).R H ≤ 2 * B.rayNorm ν (fun p => ‖H p‖ₑ) ∧
    (rayChart h hK ν).Q H ≤ B.areaQ ν (fun p => ‖H p‖ₑ) ∧
    B.srcNorm ν (fun p => ‖H p‖ₑ) ≤ 2 * (rayChart h hK ν).one H := by
  obtain ⟨h1,h2⟩ := labelMeasure_bounds (ν := ν) h
  have h3 : (4:ℝ≥0∞) ^ (1 / (2:ℝ≥0∞)).toReal = 2 := by
    rw [show (4:ℝ≥0∞) = 2 ^ (2:ℝ) by norm_num,← ENNReal.rpow_mul]
    norm_num
  have h4 (μ : Measure (ℝ × Plane)) (q r : ℝ≥0∞) :
      TransportCap.mixed μ (Icc 0 S) q r (fun z => H ((rayChart h hK ν).point z)) =
        eLpNorm (fun z : ℝ × Plane => eLpNorm (fun t =>
          ‖H (t,B.chart (PhaseSlab.planeBasis ν) (t,z))‖ₑ) r (volume.restrict (Icc 0 S))) q μ :=
    congrArg (eLpNorm · q μ) (funext fun z => (eLpNorm_enorm _).symm)
  refine ⟨?_,?_,?_⟩
  · rw [rayNorm,rayMixed_labels h]
    refine (h4 volume 2 ⊤).trans_le ((eLpNorm_mono_measure _ h1).trans_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,h3]
    rfl
  · rw [areaQ,rayMixed_labels h]
    refine (h4 volume ⊤ 2).trans_le ?_
    rw [eLpNorm_exponent_top]
    refine (eLpNormEssSup_mono_measure _ ((Measure.absolutelyContinuous_of_le h1).trans
      Measure.smul_absolutelyContinuous)).trans_eq ?_
    exact eLpNorm_exponent_top.symm
  · rw [srcNorm,rayMixed_labels h]
    refine (eLpNorm_mono_measure _ h2).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,h3]
    exact congrArg (2 * ·) (h4 volume 2 1).symm

end Norms

end Curvature.Optical.CapProducts
