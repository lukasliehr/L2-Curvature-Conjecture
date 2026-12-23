import Curvature.Measure.ChartDensity.Coordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Restriction and zero time mass

Lemma `st:fm180-2:restriction`. The squared norm of a restricted section is the integral of the
indicator of the set times the squared length. A section may have values in varying normed
fibres, and only its length enters. In time-product coordinates with a density, a fixed time
has zero mass by Tonelli, and countably many coordinate patches cover the manifold. The time
measure is the restricted Lebesgue measure, so an empty or singleton interval is included.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold
noncomputable section

namespace Curvature.Recovery

/-! ### Restriction of a section -/

section Restriction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : X → Type*}
  [∀ x, NormedAddCommGroup (V x)] (G : ∀ x, V x) {E : Set X}

/-- The squared `L²` norm of a restricted section, in the extended nonnegative reals. The two
sides use the measure restricted to `E`, on the whole space or on the subtype. -/
theorem restriction_sq (hE : MeasurableSet E) :
    eLpNorm (fun x => ‖G x‖) 2 (μ.restrict E) ^ 2 =
      ∫⁻ x, E.indicator (fun x => ‖G x‖ₑ ^ 2) x ∂μ ∧
    eLpNorm (fun x : E => ‖G x‖) 2 (μ.comap Subtype.val) ^ 2 =
      ∫⁻ x, E.indicator (fun x => ‖G x‖ₑ ^ 2) x ∂μ := by
  have h (ν : Measure X) : eLpNorm (fun x => ‖G x‖) 2 ν ^ 2 = ∫⁻ x, ‖G x‖ₑ ^ 2 ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have h₁ : eLpNorm (fun x => ‖G x‖) 2 (μ.restrict E) ^ 2 =
      ∫⁻ x, E.indicator (fun x => ‖G x‖ₑ ^ 2) x ∂μ := by
    rw [h,lintegral_indicator hE]
  refine ⟨h₁,?_⟩
  rw [← h₁,← map_comap_subtype_coe hE,(MeasurableEmbedding.subtype_coe hE).eLpNorm_map_measure]
  rfl

/-- Restriction does not increase the norm. It is a contraction on square integrable
sections, also when `E` is null. -/
theorem restriction_le (p : ℝ≥0∞) (E : Set X) :
    eLpNorm (fun x => ‖G x‖) p (μ.restrict E) ≤ eLpNorm (fun x => ‖G x‖) p μ :=
  eLpNorm_mono_measure _ Measure.restrict_le_self

end Restriction

/-! ### Mass at a fixed time -/

section Time

/-- A weighted product measure with atomless time gives zero mass to a fixed time, in any
parametrization `Φ` whose clock is the first coordinate. -/
theorem fixed_time_null {T Y Z : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace Y] [MeasurableSpace Z] {κ : Measure T} [NullSingletonClass κ]
    {ν : Measure Y} [SFinite ν] (w : T × Y → ℝ≥0∞) {Φ : T × Y → Z} {t : Z → T}
    (ht : Measurable t) (h : ∀ z, t (Φ z) = z.1) (r : T) :
    (((κ.prod ν).withDensity w).map Φ) (t ⁻¹' {r}) = 0 := by
  by_cases hm : AEMeasurable Φ ((κ.prod ν).withDensity w)
  · rw [Measure.map_apply_of_aemeasurable hm (ht (measurableSet_singleton r))]
    refine withDensity_absolutelyContinuous _ _ ?_
    have hs : Φ ⁻¹' (t ⁻¹' {r}) = {r} ×ˢ univ := by
      ext z
      simp [h z]
    rw [hs,Measure.prod_prod,measure_singleton,zero_mul]
  · rw [Measure.map_of_not_aemeasurable hm,Measure.coe_zero,Pi.zero_apply]

/-- One coordinate patch of a time product. -/
theorem patch_null {T Y W : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace Y] [MeasurableSpace W] {κ : Measure T} [NullSingletonClass κ]
    {ν : Measure W} [SFinite ν] {m : Measure (T × Y)} {w : T × W → ℝ≥0∞} {φ : W → Y}
    {U : Set (T × Y)}
    (h : m.restrict U = ((κ.prod ν).withDensity w).map fun z => (z.1,φ z.2)) (r : T) :
    m.restrict U (Prod.fst ⁻¹' {r}) = 0 := by
  rw [h]
  exact fixed_time_null w (Φ := fun z => (z.1,φ z.2)) measurable_fst (fun _ => rfl) r

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
  [SecondCountableTopology Y] [MeasurableSpace Y]

/-- Lemma `st:fm180-2:restriction`, zero time mass. The measure `m` on `J × Y` is given near
every point of `Y` by a density `ρ` relative to the restricted Lebesgue time and a coordinate
Lebesgue measure `ν`, in the coordinates `(t,y)` of a chart of `Y`. In particular `ρ` may be a
smooth positive density. The slice at any time of `J` is null. -/
theorem time_slice_null {J : Set ℝ} (hJ : J.OrdConnected) {m : Measure (J × Y)}
    (ν : Measure E) [SFinite ν]
    (h : ∀ y : Y, ∃ (X : MetricCoordinates I Y) (ρ : ℝ × E → ℝ), y ∈ X.target ∧
      m.restrict (Prod.snd ⁻¹' X.target) =
        ((((volume : Measure ℝ).comap Subtype.val).prod (ν.restrict X.source)).withDensity
          fun z : J × E => ENNReal.ofReal (ρ (z.1,z.2))).map fun z => (z.1,X.toFun z.2))
    (r : J) : m ({r} ×ˢ univ) = 0 := by
  have hn : NullSingletonClass ((volume : Measure ℝ).comap (Subtype.val : J → ℝ)) := ⟨fun s => by
    rw [(MeasurableEmbedding.subtype_coe hJ.measurableSet).comap_apply,image_singleton]
    exact measure_singleton _⟩
  choose X ρ hX hρ using h
  obtain ⟨S,hS,hc⟩ := isOpen_iUnion_countable (fun y => (X y).target) fun y => (X y).target_open
  have hu : (⋃ y ∈ S, (X y).target) = univ := by
    rw [hc]
    exact eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y,hX y⟩
  have he : ({r} ×ˢ univ : Set (J × Y)) = Prod.fst ⁻¹' {r} := by
    ext z
    simp
  have hz (y : Y) : m.restrict (Prod.snd ⁻¹' (X y).target) ({r} ×ˢ univ) = 0 := by
    rw [he]
    exact patch_null (hρ y) r
  refine measure_mono_null (t := ⋃ y ∈ S, ({r} ×ˢ univ) ∩ Prod.snd ⁻¹' (X y).target) ?_ ?_
  · intro z hz
    have hy : z.2 ∈ ⋃ y ∈ S, (X y).target := hu ▸ mem_univ _
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨y,hy,hz,hm⟩
  · refine (measure_biUnion_null_iff hS).mpr fun y _ => ?_
    rw [← Measure.restrict_apply (he ▸ measurable_fst (measurableSet_singleton r))]
    exact hz y

/-- The restricted Lebesgue time measure of an empty or singleton interval is zero. Hence a
measure with a product density on such an interval vanishes. -/
theorem degenerate_time {J : Set ℝ} (hJ : J.Subsingleton) :
    (volume : Measure ℝ).comap (Subtype.val : J → ℝ) = 0 := by
  have hm : MeasurableSet J := hJ.measurableSet
  rw [← Measure.measure_univ_eq_zero,
    (MeasurableEmbedding.subtype_coe hm).comap_apply,image_univ,Subtype.range_coe]
  exact hJ.measure_zero _

end Time

end Curvature.Recovery
