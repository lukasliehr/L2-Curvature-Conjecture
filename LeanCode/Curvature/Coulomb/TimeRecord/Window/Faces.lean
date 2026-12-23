import Curvature.Strategy.Provisional.FluxCut
import Curvature.Terminal.FramedProducts

/-!
# Restriction of the phase levels and their measures to closed subintervals

For the last paragraph of `st:a20-reference-buffer:qualitative`. Let `u_±` be the phases of a phased
product over `[0,a]`, for any `a > 0`. On a closed subinterval `[b,c]` of positive length the
restricted product and the restricted phase have their own levels, signed regions, section areas and
measures `n dt dA_t`. These are the levels, regions, areas and measures of the full product,
restricted to the times in `[b,c]`. A single time has measure zero, also for a section of infinite
area.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Angular (Space Sphere)
open Optical
open Optical.Lapse (Framed)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Strategy.Provisional (PhasePair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Window

variable {a b c : ℝ} (B : Framed a) (hbc : b < c) (hs : Icc b c ⊆ Icc 0 a)

/-- The inclusion of `[b,c] × ℝ³` in `[0,a] × ℝ³`. -/
def windowInset : Time.Domain.closedInterval hbc × Space → B.times × Space :=
  ReferenceCut.cut (K := Time.Domain.closedInterval hbc) (J := B.times) hs

theorem windowInset_range :
    range (windowInset B hbc hs) = {q : B.times × Space | q.1.val ∈ Icc b c} :=
  ProductSlab.cut_range (K := Time.Domain.closedInterval hbc) (J := B.times) hs

theorem window_field : (Terminal.window B hbc hs).field =
    inducedField A A (windowInset B hbc hs) B.field := by
  funext q
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change B.metric (incl q) (dι q u) (dι q v) =
    B.metric (incl q) (dι _ (mfderiv A A (windowInset B hbc hs) q u))
      (dι _ (mfderiv A A (windowInset B hbc hs) q v))
  rw [windowInset,ReferenceCut.cut_deriv,ReferenceCut.cut_deriv]

variable {B} (Q : PhasePair B) (σ : Sign) (θ : Sphere)

/-- The restricted phase is a phase of the restricted product. -/
theorem window_signed : Coarea.SignedPhase (V := Space) A (Terminal.window B hbc hs).field
    (Time.Domain.closedInterval hbc) (cutClock (Time.Domain.closedInterval hbc)) (fun _ => Space)
    slice σ.val (Q.phase σ θ ∘ incl) := by
  have key : ∀ G : BilinearField A (Time.Domain.closedInterval hbc × Space),
      G = inducedField A A (windowInset B hbc hs) B.field →
      Coarea.TemporalSlab (V := Space) A G (Time.Domain.closedInterval hbc)
        (cutClock (Time.Domain.closedInterval hbc)) (fun _ => Space) slice →
      Coarea.SignedPhase (V := Space) A G (Time.Domain.closedInterval hbc)
        (cutClock (Time.Domain.closedInterval hbc)) (fun _ => Space) slice σ.val
          (Q.phase σ θ ∘ incl) := by
    rintro _ rfl ht
    exact (ProductSlab.cut_etale (K := Time.Domain.closedInterval hbc) (J := B.times) hs).signed
      (Q.signed σ θ) ht
  exact key _ (window_field B hbc hs) (Terminal.window B hbc hs).temporal

/-- The measure `n dt dA_t` of the level `u_σ(·,θ) = v` of the restricted phase in the restricted
product over `[b,c]`. -/
def windowFace (v : ℝ) : Measure (Time.Domain.closedInterval hbc × Space) :=
  (window_signed hbc hs Q σ θ).face v

/-- The induced area of the section at time t of the level in the restricted product. -/
def windowArea (t v : ℝ) : Measure (Time.Domain.closedInterval hbc × Space) :=
  (window_signed hbc hs Q σ θ).sectionArea t v

theorem lintegral_windowFace (v : ℝ) {f : Time.Domain.closedInterval hbc × Space → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ q, f q ∂windowFace hbc hs Q σ θ v) = ∫⁻ t in Icc b c,
      ∫⁻ q, f q * ENNReal.ofReal (B.n (incl q)) ∂windowArea hbc hs Q σ θ t v := by
  refine ((window_signed hbc hs Q σ θ).lintegral_face v hf).trans ?_
  simp only [(Terminal.window B hbc hs).lapse_eq]
  rfl

/-- On a prefix this is the measure of the phase pair cut at the time r. -/
theorem windowFace_prefix {r : ℝ} (hr : r ∈ Ioc 0 a) (v : ℝ) :
    windowFace hr.1 (Icc_subset_Icc_right hr.2) Q σ θ v = (Q.cut hr).face σ θ v := rfl

/-- The section areas of the restricted product are those of the full product. -/
theorem windowArea_map {t : ℝ} (ht : t ∈ Icc b c) (v : ℝ) :
    (windowArea hbc hs Q σ θ t v).map (windowInset B hbc hs) = (Q.signed σ θ).sectionArea t v := by
  have H : ∀ (G : BilinearField A (Time.Domain.closedInterval hbc × Space))
      (n' : Coarea.NullSetting (V := Space) A G (Time.Domain.closedInterval hbc)
        (cutClock (Time.Domain.closedInterval hbc)) (fun _ => Space) slice
        (Coarea.oriented σ.val (Q.phase σ θ ∘ incl))),
      G = inducedField A A (windowInset B hbc hs) B.field →
      (n'.sectionMeasure t (-σ.val * v)).map (windowInset B hbc hs) =
        (Q.signed σ θ).sectionArea t v := by
    rintro _ n' rfl
    exact (ProductSlab.cut_etale hs).section_measure (Q.signed σ θ).null n'
      (ProductSlab.cut_embedding hs) hs (fun _ => ProductSlab.cut_mem_range hs) ⟨t,ht⟩ _
  exact H _ (window_signed hbc hs Q σ θ).null (window_field B hbc hs)

/-- The face measure of the restricted product is the restricted face measure. -/
theorem windowFace_map (v : ℝ) : (windowFace hbc hs Q σ θ v).map (windowInset B hbc hs) =
    (Q.face σ θ v).restrict {q | q.1.val ∈ Icc b c} := by
  have H : ∀ (G : BilinearField A (Time.Domain.closedInterval hbc × Space))
      (n' : Coarea.NullSetting (V := Space) A G (Time.Domain.closedInterval hbc)
        (cutClock (Time.Domain.closedInterval hbc)) (fun _ => Space) slice
        (Coarea.oriented σ.val (Q.phase σ θ ∘ incl))),
      G = inducedField A A (windowInset B hbc hs) B.field →
      ((n'.nuL (-σ.val * v)).map Subtype.val).map (windowInset B hbc hs) =
        (Q.face σ θ v).restrict {q | q.1.val ∈ Icc b c} := by
    rintro _ n' rfl
    exact (ProductSlab.cut_etale hs).level_measure (Q.signed σ θ).null n'
      (ProductSlab.cut_embedding hs) hs (fun _ => ProductSlab.cut_mem_range hs) _
  exact H _ (window_signed hbc hs Q σ θ).null (window_field B hbc hs)

end Window

section Closed

variable {a : ℝ} {B : Framed a} (Q : PhasePair B) (σ : Sign) (θ : Sphere) (v : ℝ)

/-- A single time contributes zero to the face measure, also if the section has infinite area. -/
theorem face_singleton (t : ℝ) : (Q.face σ θ v).restrict {q | q.1.val ∈ Icc t t} = 0 := by
  rw [Icc_self]
  exact Measure.restrict_eq_zero.mpr ((Q.signed σ θ).face_time v t)

/-- The level `{u_σ(·,θ) = v}`, the region `σ(u_σ(·,θ) - v) ≥ 0`, the section areas and the measure
`n dt dA_t` of `st:low-reference:setting`(2) on every closed subinterval of `[0,a]`. For
`[b,c]`, `b < c`, the objects of the restricted phase in the restricted product are included in
`[0,a] × ℝ³`. A single time has measure zero. -/
structure FaceRestriction : Prop where
  level : ∀ (b c : ℝ) (hbc : b < c) (hs : Icc b c ⊆ Icc 0 a),
    windowInset B hbc hs '' {q | Q.phase σ θ (incl q) = v} =
      {q | Q.phase σ θ (incl q) = v} ∩ {q | q.1.val ∈ Icc b c}
  region : ∀ (b c : ℝ) (hbc : b < c) (hs : Icc b c ⊆ Icc 0 a),
    windowInset B hbc hs '' {q | 0 ≤ σ.val * (Q.phase σ θ (incl q) - v)} =
      {q | 0 ≤ σ.val * (Q.phase σ θ (incl q) - v)} ∩ {q | q.1.val ∈ Icc b c}
  area : ∀ (b c : ℝ) (hbc : b < c) (hs : Icc b c ⊆ Icc 0 a), ∀ t ∈ Icc b c,
    (windowArea hbc hs Q σ θ t v).map (windowInset B hbc hs) = (Q.signed σ θ).sectionArea t v
  measure : ∀ (b c : ℝ) (hbc : b < c) (hs : Icc b c ⊆ Icc 0 a),
    (windowFace hbc hs Q σ θ v).map (windowInset B hbc hs) =
      (Q.face σ θ v).restrict {q | q.1.val ∈ Icc b c}
  single : ∀ t : ℝ, (Q.face σ θ v).restrict {q | q.1.val ∈ Icc t t} = 0

/-- The last paragraph of `st:a20-reference-buffer:qualitative`, for every `a > 0`. -/
theorem face_restriction : FaceRestriction Q σ θ v where
  level b c hbc hs := (image_preimage_eq_inter_range (f := windowInset B hbc hs)
    (t := {q | Q.phase σ θ (incl q) = v})).trans (by rw [windowInset_range])
  region b c hbc hs := (image_preimage_eq_inter_range (f := windowInset B hbc hs)
    (t := {q | 0 ≤ σ.val * (Q.phase σ θ (incl q) - v)})).trans (by rw [windowInset_range])
  area b c hbc hs t ht := windowArea_map hbc hs Q σ θ ht v
  measure b c hbc hs := windowFace_map hbc hs Q σ θ v
  single := face_singleton Q σ θ v

end Closed

end Curvature.Coulomb.TimeRecord
