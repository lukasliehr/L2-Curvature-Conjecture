import Curvature.Optical.Buffer.Angular.OrdinaryFields
import Curvature.Optical.Buffer.Angular.Reflect

/-!
# Norms on the optical face from the signed chart

For `st:fd115-1:ordinary` and `st:fd093-1:first`. A function on the slab whose restriction to the
face is the length of a smooth section field H of the signed chart is continuous on the face. The
density of the optical chart is at most 4 and the reflection of the labels preserves `dy`, so the
norms of `L^q(P_t)` are at most four times the norm of H in `L^q_yL^∞_t`, the bulk norm is at most
`2√K` times the one of H, and the norm `𝒯` is the one of H.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry
open Cylinder (Base domain)
open FixedFace (FaceDirection)
open Sharp (X time slab)
open Sharp.Frame (SlabField Smooth)

/-- A multiple of a finite sum of measurable functions bounds the norm. -/
theorem power_sum_le {α ι : Type*} [MeasurableSpace α] {m : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (s : Finset ι) (c : ℝ≥0) {F : ι → α → ℝ≥0∞} (hF : ∀ i ∈ s, AEMeasurable (F i) m)
    {G : α → ℝ≥0∞} (h : ∀ᵐ x ∂m, G x ≤ c * ∑ i ∈ s, F i x) :
    eLpNorm G q m ≤ c * ∑ i ∈ s, eLpNorm (F i) q m := by
  have h₁ : eLpNorm G q m ≤ c * eLpNorm (∑ i ∈ s, F i) q m :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (h.mono fun x hx => by
      simpa only [enorm_eq_self,Finset.sum_apply] using hx) q
  exact h₁.trans (mul_le_mul_right
    (eLpNorm_sum_le (fun i hi => (hF i hi).aestronglyMeasurable) hq) _)

/-- A density at most 4 costs at most the factor 4, and the factor 2 in `L²`. -/
theorem density_four {α : Type*} [MeasurableSpace α] {m : Measure α} {J : α → ℝ}
    (hJ : ∀ᵐ x ∂m, J x ≤ 4) {q : ℝ≥0∞} (hq : q ≠ ⊤) (G : α → ℝ≥0∞) :
    eLpNorm G q (m.withDensity fun x => ENNReal.ofReal (J x)) ≤
      4 ^ (1/q).toReal * eLpNorm G q m := by
  have h : (m.withDensity fun x => ENNReal.ofReal (J x)) ≤ (4:ℝ≥0∞) • m :=
    (withDensity_mono (hJ.mono fun x hx => (ENNReal.ofReal_le_ofReal hx).trans_eq
      (ENNReal.ofReal_ofNat 4))).trans_eq (withDensity_const _)
  exact (eLpNorm_mono_measure G h).trans_eq (eLpNorm_smul_measure_of_ne_top hq G 4)

namespace Face

variable (f : Face) {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The norm `‖F(t)‖_{L^q(P_t)}`. -/
def sectionPower (q : ℝ≥0∞) (F : ℝ × Space → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => F (t,x)) q (f.area B t)

/-- The ordinary length m of the phase at the angle of the face, with values in `[0,∞]`. -/
def ordinary (m : OrdinaryLength) (q : ℝ × Space) : ℝ≥0∞ :=
  ENNReal.ofReal (ordinaryLength B.phase f.θ m q)

variable {B}

theorem area_ae {t : ℝ} (ht : t ∈ Icc 0 S) : ∀ᵐ x ∂f.area B t, (t,x) ∈ f.sheet B :=
  mem_of_superset (compl_mem_ae_iff.mpr (PhaseSlab.sectionArea_compl B.phase t f.v f.θ))
    fun _ hx => ⟨ht,not_not.mp hx⟩

theorem measure_ae : ∀ᵐ p ∂f.measure B, p ∈ f.sheet B :=
  PhaseSlab.face_ae B.phase (mem_univ f.θ) f.v

theorem area_measurable {F : ℝ × Space → ℝ≥0∞} (hF : Measurable ((f.sheet B).restrict F)) {t : ℝ}
    (ht : t ∈ Icc 0 S) : AEMeasurable (fun x => F (t,x)) (f.area B t) :=
  ((f.indicator_measurable hF).comp measurable_prodMk_left).aemeasurable.congr
    ((f.area_ae ht).mono fun _ hx => indicator_of_mem hx F)

theorem measure_measurable {F : ℝ × Space → ℝ≥0∞} (hF : Measurable ((f.sheet B).restrict F)) :
    AEMeasurable F (f.measure B) :=
  (f.indicator_measurable hF).aemeasurable.congr
    (f.measure_ae.mono fun _ hx => indicator_of_mem hx F)

section Sums

variable {ι : Type*} (s : Finset ι) (c : ℝ≥0) {F : ι → ℝ × Space → ℝ≥0∞} {G : ℝ × Space → ℝ≥0∞}
    (hF : ∀ i ∈ s, Measurable ((f.sheet B).restrict (F i)))
    (hG : ∀ p ∈ f.sheet B, G p ≤ c * ∑ i ∈ s, F i p)
include hF hG

/-- Section norms from a pointwise bound on the face. -/
theorem sectionPower_sum {q : ℝ≥0∞} (hq : 1 ≤ q) {t : ℝ} (ht : t ∈ Icc 0 S) :
    f.sectionPower B q G t ≤ c * ∑ i ∈ s, f.sectionPower B q (F i) t :=
  power_sum_le hq s c (fun i hi => f.area_measurable (hF i hi) ht)
    ((f.area_ae ht).mono fun x hx => hG (t,x) hx)

/-- Bulk norms from a pointwise bound on the face. -/
theorem norm₂_sum : f.norm₂ B G ≤ c * ∑ i ∈ s, f.norm₂ B (F i) :=
  power_sum_le one_le_two s c (fun i hi => f.measure_measurable (hF i hi))
    (f.measure_ae.mono fun p hp => hG p hp)

end Sums

end Face

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

/-- The signed face in the direction of the first basis vector. -/
def I : FaceDirection K Λ F.S F.h F.η := F.direction (F.face.a 0) (F.face.a.orthonormal.1 0)

/-- The function G on the slab is on the face the length of the smooth section field H. -/
structure Represents (G : ℝ × Space → ℝ≥0∞) {r : ℕ} (H : SlabField 0 r) : Prop where
  smooth : Smooth F.S H
  value : ∀ t ∈ Icc 0 F.S, ∀ y, G (F.I.point (t,y)) = ENNReal.ofReal (F.I.leaf.length H (t,y))

variable {F}

theorem represents {m : OrdinaryLength} {r : ℕ} {H : SlabField 0 r}
    (h : F.I.FaceLength (ordinaryLength F.I.wave F.I.θ m) H) :
    F.Represents (F.face.ordinary F.B m) H where
  smooth := h.smooth
  value t ht y := by
    have h₁ := (F.same (F.face.a 0) (F.face.a.orthonormal.1 0)).ordinaryLength
      (q := F.I.point (t,y)) ht F.face.θ m
    exact congrArg ENNReal.ofReal (h₁.symm.trans (h.value (t,y) ⟨ht,mem_univ _⟩))

namespace Represents

variable {G : ℝ × Space → ℝ≥0∞} {r : ℕ} {H : SlabField 0 r} (h : F.Represents G H)
include h

theorem chart {t : ℝ} (ht : t ∈ Icc 0 F.S) (y : X) :
    G (F.face.chart F.B (t,y)) = ENNReal.ofReal (F.I.leaf.length H (t,-y)) := by
  rw [F.chart_eq (F.face.a 0) (F.face.a.orthonormal.1 0) ht]
  exact h.value t ht (-y)

theorem measurable : Measurable ((F.face.sheet F.B).restrict G) := by
  have hc := F.face.chart_diffeo F.charts
  have h₀ : F.face.sheet F.B ⊆ Icc 0 F.S ×ˢ univ := fun p hp => ⟨hp.1,mem_univ _⟩
  have h₁ : ContinuousOn (fun p => ENNReal.ofReal (F.I.leaf.length H
      (p.1,-F.face.labels F.B p))) (F.face.sheet F.B) :=
    ENNReal.continuous_ofReal.comp_continuousOn ((F.I.leaf.length_continuous h.smooth).comp
      (continuousOn_fst.prodMk
        ((F.face.labels_contDiffOn F.charts).continuousOn.mono h₀).neg)
      fun p hp => ⟨hp.1,mem_univ _⟩)
  refine (continuousOn_iff_continuous_restrict.mp (h₁.congr fun p hp => ?_)).measurable
  have h₂ := h.chart hp.1 (F.face.labels F.B p)
  rwa [hc.2.2.2.2.1 p hp] at h₂

/-- `‖G(t)‖_{L^q(P_t)} ≤ 4‖H‖_{L^q_yL^∞_t}` at every time, the caps included. -/
theorem section_le {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) {t : ℝ} (ht : t ∈ Icc 0 F.S) :
    F.face.sectionPower F.B q G t ≤ 4 * F.I.leaf.mixed H q := by
  have hp : Measurable fun y : X => F.face.point F.B (t,y) :=
    (continuousOn_univ.mp ((F.face.point_contDiffOn F.charts).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
        fun y _ => ⟨ht,mem_univ _⟩)).measurable
  have hm := (F.face.area_measurable h.measurable ht).aestronglyMeasurable
  have he : ((4:ℝ≥0∞) ^ (1/q).toReal) ≤ 4 := by
    have h₁ : (1/q).toReal ≤ 1 := by
      rw [one_div,ENNReal.toReal_inv]
      exact inv_le_one_of_one_le₀ (ENNReal.toReal_one ▸ ENNReal.toReal_mono hq' hq)
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num) h₁
  rw [F.face.area_chart F.charts ht] at hm
  rw [Face.sectionPower,F.face.area_chart F.charts ht,eLpNorm_map_measure hm hp.aemeasurable]
  refine (density_four (.of_forall fun y => (F.face.density_two F.charts ht y).2) hq' _).trans
    (mul_le_mul' he ?_)
  have h₂ : MeasurePreserving (fun y : X => -y) := Measure.measurePreserving_neg volume
  rw [PlaneEnergy.mixed,← eLpNorm_comp_measurePreserving
    (F.I.leaf.measurable_ray h.smooth).aestronglyMeasurable h₂]
  refine eLpNorm_mono_enorm fun y => ?_
  rw [enorm_eq_self,enorm_eq_self]
  exact (h.chart ht y).trans_le (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 F.S) =>
    ENNReal.ofReal (F.I.leaf.length H (t,-y))) t ht)

/-- `‖G‖₂ ≤ 2√K‖H‖₂` for the measures `dt dA_t` of the two charts. -/
theorem bulk_le : F.face.norm₂ F.B G ≤
    ENNReal.ofReal (2*√K) * eLpNorm (F.I.leaf.length H) 2 F.I.leaf.μ := by
  have hm := (F.face.measure_measurable h.measurable).aestronglyMeasurable
  have hs : MeasurableSet (Icc 0 F.S ×ˢ (univ : Set X)) := measurableSet_Icc.prod .univ
  have hr : ∀ᵐ z ∂slab F.S, z ∈ Icc 0 F.S ×ˢ (univ : Set X) := by
    rw [Sharp.slab_closed]
    exact ae_restrict_mem hs
  have hc : AEMeasurable (F.face.chart F.B) (slab F.S) := by
    rw [Sharp.slab_closed]
    exact (F.face.chart_diffeo F.charts).1.continuousOn.aemeasurable hs
  rw [F.face.measure_chart F.charts] at hm
  rw [Face.norm₂,F.face.measure_chart F.charts,eLpNorm_map_measure hm
    (hc.mono_ac (withDensity_absolutelyContinuous _ _))]
  have h₁ := density_four (hr.mono fun z hz => (F.face.density_two F.charts hz.1 z.2).2)
    ENNReal.ofNat_ne_top (G ∘ F.face.chart F.B) (q := 2)
  have h₂ : (4:ℝ≥0∞) ^ (1/2:ℝ≥0∞).toReal = ENNReal.ofReal 2 := by
    have h₃ : (4:ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
    have h₄ : (1/2:ℝ≥0∞).toReal = 1/2 := by simp
    rw [h₃,h₄,ENNReal.ofReal_rpow_of_pos (by norm_num),← Real.sqrt_eq_rpow,
      show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq zero_le_two]
  have h₅ : MeasurePreserving (fun z : ℝ × X => (z.1,-z.2)) (slab F.S) (slab F.S) :=
    (MeasurePreserving.id (time F.S)).prod (Measure.measurePreserving_neg volume)
  have h₆ : AEStronglyMeasurable (F.I.leaf.length H) (slab F.S) := by
    rw [Sharp.slab_closed]
    exact (F.I.leaf.length_continuous h.smooth).aestronglyMeasurable hs
  have h₇ : eLpNorm (G ∘ F.face.chart F.B) 2 (slab F.S) =
      eLpNorm (F.I.leaf.length H) 2 (slab F.S) := by
    rw [← eLpNorm_comp_measurePreserving h₆ h₅]
    refine eLpNorm_congr_enorm_ae (hr.mono fun z hz => ?_)
    rw [enorm_eq_self]
    exact (h.chart hz.1 z.2).trans (Real.enorm_eq_ofReal (F.I.leaf.length_nonneg H _)).symm
  have h₈ := (Sharp.Frame.slab_norm F.I.leaf.P (F.I.leaf.length H) 2 (T := F.S)).2
  rw [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow] at h₈
  rw [h₂,h₇] at h₁
  refine h₁.trans ((mul_le_mul_right h₈ _).trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two,mul_assoc]
  rfl

/-- `‖G‖_𝒯 = ‖H‖_{L²_yL^∞_t}`. -/
theorem trace_eq : F.face.normT F.B G = F.I.leaf.S H :=
  (F.norm_field _ _ h.smooth h.value).1

/-- Pointwise bounds on the face. -/
theorem sup_le {A : ℝ} (hA : ∀ y ∈ domain F.S, F.I.leaf.length H y ≤ A) {p : ℝ × Space}
    (hp : p ∈ F.face.sheet F.B) : G p ≤ ENNReal.ofReal A := by
  have h₂ := h.chart hp.1 (F.face.labels F.B p)
  rw [(F.face.chart_diffeo F.charts).2.2.2.2.1 p hp] at h₂
  rw [h₂]
  exact ENNReal.ofReal_le_ofReal (hA _ ⟨hp.1,mem_univ _⟩)

end Represents

end SignedFace

end Curvature.Optical.Buffer
