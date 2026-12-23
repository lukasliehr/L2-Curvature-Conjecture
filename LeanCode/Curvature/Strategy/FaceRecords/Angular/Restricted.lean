import Curvature.Optical.FixedFace.Traces.Labels
import Curvature.Strategy.Provisional.Ordinary.FaceNorms
import Curvature.Strategy.Provisional.Transition

/-!
# Restricted magnitudes in the graph and the angular labels

For `st:fd152-4:angular`. The five extended norms of a magnitude restricted to a part of the face
use essential suprema. The planar transition between the labels preserves null sets, carries the
bulk measure of one chart to the bulk measure of the other one and has a determinant between `D⁻²`
and `D²`. Hence the norm `S` changes by at most the factor `D` and the other four norms agree.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry (ChartNorm timeSquare timeSup weighted)
open Optical.FixedFace.Traces.Labels (comp_bounds)
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}

/-- Two densities with the same weighted measure give the same norms. -/
theorem eval_density {s : ℝ} {w w' : ℝ × R₂ → ℝ} (h : weighted s w = weighted s w') (N : ChartNorm)
    (f : ℝ × R₂ → ℝ≥0∞) : N.eval s w f = N.eval s w' f := by
  cases N <;> simp only [ChartNorm.eval,h]

namespace FaceChart
variable (C C' : FaceChart T σ θ) (c : ℝ)

/-- The magnitude of a field on the face `{v_σ = c}` as a function on the strip `[0,S] × ℝ²`. -/
def magnitude (m : Event → ℝ) : ℝ × R₂ → ℝ≥0∞ :=
  (Icc 0 S ×ˢ univ).indicator fun y => ENNReal.ofReal (m (C.face c y))

/-- The five extended norms of a magnitude restricted to the part `A` of the strip. The norms `S`
and `Q` use `dt` and `dy`, the other three the bulk measure `n√det γ dt dy`. -/
def restricted (A : Set (ℝ × R₂)) (N : ChartNorm) (m : Event → ℝ) : ℝ≥0∞ :=
  N.eval S (C.bulkDensity c) (A.indicator (C.magnitude c m))

variable {C C' c}

theorem restricted_mono {A A' : Set (ℝ × R₂)} (h : A ⊆ A') (N : ChartNorm) (m : Event → ℝ) :
    C.restricted c A N m ≤ C.restricted c A' N m :=
  N.mono fun z _ => indicator_le_indicator_of_subset h (fun _ => zero_le) z

/-- All representatives of a restriction modulo null sets of `dt dy` give the same norms. -/
theorem restricted_congr {A A' : Set (ℝ × R₂)} (h : A =ᵐ[Sharp.slab S] A') (N : ChartNorm)
    (m : Event → ℝ) : C.restricted c A N m = C.restricted c A' N m :=
  N.congr (indicator_ae_eq_of_ae_eq_set h)

theorem strip_injOn (C : FaceChart T σ θ) (c : ℝ) : InjOn (C.face c) (Icc 0 S ×ˢ univ) := by
  rintro ⟨t,y⟩ hq ⟨t',y'⟩ - he
  have h₁ : t = t' := congrArg Prod.fst he
  subst h₁
  have h₂ : C.X (t,(c,y)) = C.X (t,(c,y')) := congrArg Prod.snd he
  have h₃ := congrArg (fun x => C.inverse (t,x)) h₂
  have h₄ := (C.slices.right t hq.1 (c,y)).symm.trans (h₃.trans (C.slices.right t hq.1 (c,y')))
  have h₅ : y = y' := congrArg Prod.snd h₄
  rw [h₅]

section Change
variable {Z : R₂ → R₂}

/-- The change of the planar label at fixed time. -/
def lift (Z : R₂ → R₂) (p : ℝ × R₂) : ℝ × R₂ := (p.1,Z p.2)

theorem magnitude_change (h : ∀ p : ℝ × R₂, p.1 ∈ Icc 0 S → C'.face c (lift Z p) = C.face c p)
    (m : Event → ℝ) : C.magnitude c m = C'.magnitude c m ∘ lift Z := by
  classical
  funext p
  by_cases hp : p.1 ∈ Icc 0 S
  · have h₁ : p ∈ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := ⟨hp,mem_univ _⟩
    have h₂ : lift Z p ∈ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := ⟨hp,mem_univ _⟩
    rw [Function.comp_apply,magnitude,magnitude,indicator_of_mem h₁,indicator_of_mem h₂,h p hp]
  · have h₁ : p ∉ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := fun h => hp h.1
    have h₂ : lift Z p ∉ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := fun h => hp h.1
    rw [Function.comp_apply,magnitude,magnitude,indicator_of_notMem h₁,indicator_of_notMem h₂]

/-- The bulk measures of two charts of a face correspond under the change of labels. -/
theorem weighted_change (hZ : Continuous Z)
    (h : ∀ p : ℝ × R₂, p.1 ∈ Icc 0 S → C'.face c (lift Z p) = C.face c p) :
    (weighted S (C.bulkDensity c)).map (lift Z) = weighted S (C'.bulkDensity c) := by
  have hm : MeasurableSet (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := measurableSet_Icc.prod .univ
  have hl : Continuous (lift Z) := by unfold lift; fun_prop
  have hae (C : FaceChart T σ θ) :
      ∀ᵐ p ∂weighted S (C.bulkDensity c), p ∈ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) :=
    AngularGeometry.ae_weighted (ChartNorm.ae_chart fun _ hz => hz)
  have hf (C : FaceChart T σ θ) : AEMeasurable (C.face c) (weighted S (C.bulkDensity c)) :=
    (C.face_aemeasurable le_rfl c).1.mono_ac (withDensity_absolutelyContinuous _ _)
  refine Measure.ext fun B hB => ?_
  set E := C'.face c '' (B ∩ Icc 0 S ×ˢ univ) with hE
  have hE' : MeasurableSet E := (hB.inter hm).image_of_continuousOn_injOn
    ((C'.face_continuousOn c).mono inter_subset_right)
    ((C'.strip_injOn c).mono inter_subset_right)
  have h₁ : ∀ p ∈ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)), C'.face c p ∈ E ↔ p ∈ B := by
    intro p hp
    refine ⟨?_,fun hpB => ⟨p,⟨hpB,hp⟩,rfl⟩⟩
    rintro ⟨p',⟨hB',hp'⟩,he⟩
    rwa [← C'.strip_injOn c hp' hp he]
  have h₂ := C.faceMeasure_map le_rfl c
  have h₃ := C'.faceMeasure_map le_rfl c
  have h₄ : (weighted S (C.bulkDensity c)).map (C.face c) E =
      (weighted S (C'.bulkDensity c)).map (C'.face c) E :=
    congrArg (fun μ : Measure Event => μ E) (h₂.symm.trans h₃)
  rw [Measure.map_apply_of_aemeasurable (hf C) hE',
    Measure.map_apply_of_aemeasurable (hf C') hE'] at h₄
  rw [Measure.map_apply hl.measurable hB]
  refine (measure_congr ?_).trans (h₄.trans (measure_congr ?_))
  · filter_upwards [hae C] with p hp
    refine propext ?_
    change lift Z p ∈ B ↔ C.face c p ∈ E
    rw [← h p hp.1]
    exact (h₁ (lift Z p) ⟨hp.1,mem_univ _⟩).symm
  · filter_upwards [hae C'] with p hp
    exact propext (h₁ p hp)

end Change

end FaceChart

/-! ### The two labels -/

namespace PrefixLabels
variable {h : UniformDatum T Λ} {o : T.slab.Oriented} {L : PrefixLabels h o} {D : ℝ}

/-- The transition from graph to angular labels on the strip of the face `{v_σ = c}`. -/
def strip (L : PrefixLabels h o) (σ : Sign) (θ : Sphere) (c : ℝ) : ℝ × R₂ → ℝ × R₂ :=
  FaceChart.lift (L.planar σ θ c)

theorem strip_face (L : PrefixLabels h o) (σ : Sign) (θ : Sphere) (c : ℝ) (p : ℝ × R₂)
    (hp : p.1 ∈ Icc 0 S) :
    (L.angularChart σ θ).face c (L.strip σ θ c p) = (L.graphChart σ θ).face c p :=
  L.face_planar σ θ c hp

theorem strip_quasi (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) :
    Measure.QuasiMeasurePreserving (L.strip σ θ c) (Sharp.slab S) (Sharp.slab S) := by
  have hD := pow_pos (zero_lt_one.trans_le H.one) 2
  have hZ : Measure.QuasiMeasurePreserving (L.planar σ θ c) (volume : Measure R₂) volume := by
    refine ⟨(L.planar σ θ c).continuous.measurable,?_⟩
    refine (Measure.absolutelyContinuous_of_le (FixedFace.Traces.Labels.map_le
      (Φ := (L.planar σ θ c).toEquiv) hD ((L.planar σ θ c).contDiff.of_le (by simp))
        fun y => (H.planar_det σ θ c y).1)).trans ?_
    exact Measure.smul_absolutelyContinuous
  exact MeasureTheory.QuasiMeasurePreserving.prodMap (.id _) hZ

namespace Comparison
variable (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {A : Set (ℝ × R₂)} {m : Event → ℝ}
include H

/-- The restricted norms of a Borel magnitude in the graph labels cost at most the factor `D` for
`S`, and they agree with the ones in the angular labels for the other norms. The part `A` is
measurable in the completion of `dt dy`. -/
theorem restricted_comparison (hm : Measurable ((L.angularChart σ θ).magnitude c m))
    (hA : NullMeasurableSet A (Sharp.slab S)) (N : ChartNorm) :
    (L.graphChart σ θ).restricted c (L.strip σ θ c ⁻¹' A) N m ≤
        ENNReal.ofReal D * (L.angularChart σ θ).restricted c A N m ∧
      (N ≠ .S → (L.graphChart σ θ).restricted c (L.strip σ θ c ⁻¹' A) N m =
        (L.angularChart σ θ).restricted c A N m) := by
  classical
  have h1 : 1 ≤ ENNReal.ofReal D := ENNReal.one_le_ofReal.mpr H.one
  have hD : 1 ≤ D^2 := one_le_pow₀ H.one
  obtain ⟨A',-,hA',he⟩ := hA.exists_measurable_superset_ae_eq
  have hq := L.strip_quasi H σ θ c
  have he' : L.strip σ θ c ⁻¹' A' =ᵐ[Sharp.slab S] L.strip σ θ c ⁻¹' A := hq.preimage_ae_eq he
  rw [← FaceChart.restricted_congr he',← FaceChart.restricted_congr he]
  set g := A'.indicator ((L.angularChart σ θ).magnitude c m) with hgd
  have hg : Measurable g := hm.indicator hA'
  have hf : (L.strip σ θ c ⁻¹' A').indicator ((L.graphChart σ θ).magnitude c m) =
      g ∘ L.strip σ θ c := by
    rw [FaceChart.magnitude_change (C := L.graphChart σ θ) (C' := L.angularChart σ θ)
      (L.strip_face σ θ c) m]
    rfl
  have hw : (weighted S ((L.graphChart σ θ).bulkDensity c)).map (L.strip σ θ c) =
      weighted S ((L.angularChart σ θ).bulkDensity c) :=
    FaceChart.weighted_change (L.planar σ θ c).continuous (L.strip_face σ θ c)
  have hl : Measurable (L.strip σ θ c) := hq.measurable
  have hZ {u : R₂ → ℝ≥0∞} (hu : Measurable u) (p : ℝ≥0∞) :=
    comp_bounds (zero_lt_one.trans_le hD) (Φ := (L.planar σ θ c).toEquiv)
      ((L.planar σ θ c).contDiff.of_le (by simp)) (fun y => (H.planar_det σ θ c y).1)
      (fun y => (H.planar_det σ θ c y).2) hu p
  have hall : N ≠ .S → (L.graphChart σ θ).restricted c (L.strip σ θ c ⁻¹' A') N m =
      (L.angularChart σ θ).restricted c A' N m := by
    intro hN
    rw [FaceChart.restricted,FaceChart.restricted,hf]
    cases N with
    | S => exact absurd rfl hN
    | Q =>
      have h₁ := hZ (AngularGeometry.measurable_timeSquare (s := S) hg) ⊤
      simp only [ENNReal.div_top,ENNReal.toReal_zero,Real.rpow_zero,ENNReal.ofReal_one,one_mul,
        eLpNorm_exponent_top] at h₁
      exact le_antisymm h₁.1 h₁.2
    | two =>
      change (∫⁻ z, (g (L.strip σ θ c z)) ^ (2:ℝ) ∂_) ^ (1/2:ℝ) = (∫⁻ z, g z ^ (2:ℝ) ∂_) ^ (1/2:ℝ)
      rw [← hw,lintegral_map (hg.pow_const _) hl]
    | four =>
      change (∫⁻ z, (g (L.strip σ θ c z)) ^ (4:ℝ) ∂_) ^ (1/4:ℝ) = (∫⁻ z, g z ^ (4:ℝ) ∂_) ^ (1/4:ℝ)
      rw [← hw,lintegral_map (hg.pow_const _) hl]
    | top =>
      change essSup (g ∘ L.strip σ θ c) _ = essSup g _
      rw [← hw]
      exact (essSup_map_measure_of_measurable hg hl.aemeasurable).symm
  refine ⟨?_,hall⟩
  by_cases hN : N = .S
  · subst hN
    rw [FaceChart.restricted,FaceChart.restricted,hf]
    have h₁ := (hZ (AngularGeometry.measurable_timeSup (s := S) hg) 2).1
    have h₂ : (D^2) ^ ((1/(2:ℝ≥0∞)).toReal) = D := by
      rw [show (1/(2:ℝ≥0∞)).toReal = 1/2 by norm_num,← Real.sqrt_eq_rpow,
        Real.sqrt_sq (zero_le_one.trans H.one)]
    rw [h₂] at h₁
    change (∫⁻ y, timeSup S g (L.planar σ θ c y) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
      _ * (∫⁻ y, timeSup S g y ^ (2:ℝ)) ^ (1/2:ℝ)
    rw [AngularGeometry.power_two volume (fun y => timeSup S g (L.planar σ θ c y)),
      AngularGeometry.power_two]
    exact h₁
  · rw [hall hN]
    exact le_mul_of_one_le_left (zero_le) h1

/-- The full norms of a Borel magnitude bound every restriction in the graph labels. -/
theorem restricted_graph (hm : Measurable ((L.angularChart σ θ).magnitude c m))
    (A : Set (ℝ × R₂)) (N : ChartNorm) : (L.graphChart σ θ).restricted c A N m ≤
      ENNReal.ofReal D * (L.angularChart σ θ).restricted c univ N m :=
  (FaceChart.restricted_mono (subset_univ A) N m).trans
    (H.restricted_comparison σ θ c hm .univ N).1

end Comparison
end PrefixLabels

end Curvature.Strategy.Provisional
