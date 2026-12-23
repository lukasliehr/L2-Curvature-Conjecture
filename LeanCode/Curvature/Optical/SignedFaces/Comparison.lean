import Curvature.Optical.SignedFaces.Tensors
import Curvature.Optical.SignedPhase.Restrict

/-!
# Transported coordinates and measure comparison on the signed optical faces

Lemma `st:fd149-2:chart`. For each sign the function `u_σ` is a fixed signed phase with the
comparison number 2 on every positive-length closed restriction. The angular chart is a
diffeomorphism onto the face, or its restriction, with the time vector `nL`. With `D = 9·2⁶` the
section metric satisfies `D⁻¹I ≤ γ ≤ DI` and `∂_tγ = 2nχ`, the density `J = √det γ` lies in
`[D⁻¹,D]`, and `nJ` lies in `[(2D)⁻¹,D]`. The section area `dA_t` and the face measure
`dν_H = n dt dA_t`, which are defined without a chart, have the densities `J` and `nJ` in every
transported chart.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere planeAt)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open ShortNull (Strip)
open Strategy (Sign)
open TimeCut (Cut Structure)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ}

/-! ### The intrinsic measures -/

section Measures

variable (W : SignedFaces D) (σ : Sign) (θ : Sphere)

/-- At a fixed angle the function `U = σu_σ` is a signed phase of sign one on the closed slab. -/
theorem signed : Coarea.SignedPhase (V := Space) A D.field D.times (cutClock D.times)
    (fun _ => Space) slice 1 (fun p => W.U σ (p,θ)) :=
  (W.U_phase σ).fixed D.temporal cut_clock θ

/-- At a fixed angle the function `u_σ` is a signed phase of sign σ on the closed slab. -/
theorem signed_phase : Coarea.SignedPhase (V := Space) A D.field D.times (cutClock D.times)
    (fun _ => Space) slice σ.val (fun p => W.u σ (p,θ)) :=
  (W.phase σ).fixed D.temporal cut_clock θ

/-- **Closed restrictions.** On every positive-length closed restriction the functions `u_σ` and
`U = σu_σ` are fixed signed phases with the comparison number 2. -/
theorem restricted {r s : ℝ} (hrs : r < s)
    (hK : (Time.Domain.closedInterval hrs).carrier ⊆ D.times.carrier)
    (C : Structure A (cutClock D.times) (Time.Domain.closedInterval hrs)) :
    letI := C.charts
    letI := C.manifold
    FixedPhase (V := Space) (𝓡∂ 4) (C.metric D.field) (Time.Domain.closedInterval hrs)
        (cutClock D.times ∘ Subtype.val) (fun _ => Space)
        ((W.fixed σ).slab.toTemporalSlab.cutLevel hK)
        ((W.fixed σ).slab.toTemporalSlab.cut hK C).orientation ((W.fixed σ).restrictMap hrs hK)
        σ.val (fun w => W.u σ (w.1.val,w.2)) r s 2 ∧
      FixedPhase (V := Space) (𝓡∂ 4) (C.metric D.field) (Time.Domain.closedInterval hrs)
        (cutClock D.times ∘ Subtype.val) (fun _ => Space)
        ((W.positive σ).slab.toTemporalSlab.cutLevel hK)
        ((W.positive σ).slab.toTemporalSlab.cut hK C).orientation
        ((W.positive σ).restrictMap hrs hK) 1 (fun w => W.U σ (w.1.val,w.2)) r s 2 :=
  ⟨(W.fixed σ).restrict hrs hK C,(W.positive σ).restrict hrs hK C⟩

/-- The induced area `dA_t` of the section `P_t = H ∩ Σ_t`, as a measure on the closed slab. -/
def area (v t : ℝ) : Measure (D.times × Space) := (W.signed σ θ).sectionArea t v

/-- The measure `dν_H = n dt dA_t` of the face `H = {U(·,θ) = v}`. -/
def faceMeasure (v : ℝ) : Measure (D.times × Space) := (W.signed σ θ).face v

/-- The face measure is the time integral of the section areas with the lapse as density. -/
theorem lintegral_faceMeasure (v : ℝ) {f : D.times × Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂W.faceMeasure σ θ v = ∫⁻ t in Icc 0 S, ∫⁻ p, f p *
      ENNReal.ofReal (lapse A D.field (cutClock D.times) p) ∂W.area σ θ v t :=
  (W.signed σ θ).lintegral_face v hf

/-- The caps have measure zero. -/
theorem faceMeasure_time (v t : ℝ) :
    W.faceMeasure σ θ v {p | cutClock D.times p = t} = 0 := (W.signed σ θ).face_time v t

end Measures

namespace FaceChart

variable {W : SignedFaces D} {σ : Sign} {θ : Sphere} {v K : ℝ} (C : FaceChart W σ θ v K)
    {z : ℝ × X}

/-- The density `J = √det γ` of the section area. -/
def J (z : ℝ × X) : ℝ := C.slab.ρ z

/-- The lapse in the labels of the chart. -/
def n (z : ℝ × X) : ℝ := lapse A D.field (cutClock D.times) (C.Φ z)

theorem n_mem (z : ℝ × X) : C.n z ∈ Icc (1/2 : ℝ) 1 := by
  rw [n,D.lapse_eq]
  exact D.lapse _ (incl_mem (C.Φ z))

theorem J_eq (z : ℝ × X) : C.J z = √(Matrix.of fun i j : Fin 2 =>
    C.slab.γ z (Sobolev.axis i) (Sobolev.axis j)).det := rfl

/-- `K⁻¹ ≤ J ≤ K` and `(2K)⁻¹ ≤ nJ ≤ K`. -/
theorem density_bounds (hz : z ∈ Strip 0 S) :
    C.J z ∈ Icc K⁻¹ K ∧ C.n z * C.J z ∈ Icc (2*K)⁻¹ K := by
  have h := C.slab.ρ_bounds hz
  have hn := C.n_mem z
  have hK : 0 < K⁻¹ := inv_pos.mpr (zero_lt_one.trans_le C.one_le)
  have hJ : 0 < C.J z := hK.trans_le h.1
  refine ⟨h,?_,?_⟩
  · rw [mul_inv]
    exact mul_le_mul (by simpa using hn.1) h.1 hK.le (by linarith [hn.1])
  · exact (mul_le_of_le_one_left hJ.le hn.2).trans h.2

theorem carrier_eq : C.slab.carrier =
    {p | W.U σ (p,θ) = v ∧ cutClock D.times p ∈ Icc 0 S} :=
  Set.ext fun p => ⟨fun h => ⟨h,p.1.property⟩,fun h => h.1⟩

/-- The section area has the density `J` in every transported chart. -/
theorem area_eq {t : ℝ} (ht : t ∈ Icc 0 S) : W.area σ θ v t = C.slab.areaAt t :=
  (W.signed σ θ).sectionArea_chart C.slab C.carrier_eq Subset.rfl ht

/-- The face measure has the density `nJ` in every transported chart. -/
theorem face_eq : W.faceMeasure σ θ v = C.slab.nullMeasure := by
  have h := (W.signed σ θ).face_chart C.slab C.carrier_eq Subset.rfl
  have hu : cutClock D.times ⁻¹' Icc 0 S = univ := eq_univ_of_forall fun p => p.1.property
  rwa [hu,Measure.restrict_univ] at h

theorem lintegral_area {t : ℝ} (ht : t ∈ Icc 0 S) {f : D.times × Space → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p, f p ∂W.area σ θ v t =
      ∫⁻ y, f (C.Φ (t,y)) * ENNReal.ofReal (C.J (t,y)) := by
  rw [C.area_eq ht,C.slab.areaAt_eq ht,ShortNull.SurfaceChart.lintegral_area _ hf]
  exact lintegral_congr fun y => by rw [C.slab.chart_density ht]; rfl

theorem lintegral_face {f : D.times × Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂W.faceMeasure σ θ v =
      ∫⁻ z in Strip 0 S, f (C.Φ z) * ENNReal.ofReal (C.n z * C.J z) := by
  rw [C.face_eq]
  exact C.slab.lintegral_null hf

/-- The level `U = v` is the level `u_σ = σv`. -/
theorem phase_carrier : C.slab.carrier =
    {p | W.u σ (p,θ) = σ.val * v ∧ cutClock D.times p ∈ Icc 0 S} := by
  refine C.carrier_eq.trans (Set.ext fun p => and_congr_left fun _ => ?_)
  constructor
  · intro h
    rw [← h,U,← mul_assoc,sign_square,one_mul]
  · intro h
    rw [U,h,← mul_assoc,sign_square,one_mul]

include C in
/-- The measures of the levels of `u_σ` itself are the same measures. -/
theorem phase_measures : (∀ t ∈ Icc 0 S, (W.signed_phase σ θ).sectionArea t (σ.val * v) =
    W.area σ θ v t) ∧ (W.signed_phase σ θ).face (σ.val * v) = W.faceMeasure σ θ v := by
  refine ⟨fun t ht => ?_,?_⟩
  · rw [C.area_eq ht]
    exact (W.signed_phase σ θ).sectionArea_chart C.slab C.phase_carrier Subset.rfl ht
  · have h := (W.signed_phase σ θ).face_chart C.slab C.phase_carrier Subset.rfl
    have hu : cutClock D.times ⁻¹' Icc 0 S = univ := eq_univ_of_forall fun p => p.1.property
    rw [hu,Measure.restrict_univ] at h
    exact h.trans C.face_eq.symm

/-- The chart maps the strip over a shorter interval onto the restriction of the face. -/
theorem image_restrict {r s : ℝ} (hrs : Icc r s ⊆ Icc 0 S) :
    C.Φ '' Strip r s = {p ∈ W.face σ θ v | cutClock D.times p ∈ Icc r s} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' : z ∈ Strip 0 S := ⟨hrs hz.1,hz.2⟩
    refine ⟨C.level hz',?_⟩
    change (C.Φ z).1.val ∈ Icc r s
    rw [C.over_time z hz']
    exact hz.1
  · rintro ⟨hp,ht⟩
    rw [← C.image] at hp
    obtain ⟨z,hz,rfl⟩ := hp
    change (C.Φ z).1.val ∈ Icc r s at ht
    rw [C.over_time z hz] at ht
    exact ⟨z,⟨ht,mem_univ _⟩,rfl⟩

end FaceChart

end Curvature.Optical.SignedFaces
