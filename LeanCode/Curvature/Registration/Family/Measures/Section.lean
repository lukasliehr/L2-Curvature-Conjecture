import Curvature.Registration.Family.Measures.Area

/-!
# Restriction of every fixed-time section

For `st:fm195-2:strip-energy` and `st:a20-low-transfer-masks:balance`,
glue the area measures on regular-level patches. The complement of
the compact set carries zero mass for the restrictions. The proof
does not choose any exceptional set of phase values or times.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitPhase.Face
open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open Coarea NullSetting

attribute [local instance] UnitPhase.leafCountable

variable {terminal : Bool} {R : UnitSlab terminal} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {O : Bel.OpticalChart} (T : Link R O) {Q : Bel.Phase O}
    (C : Bel.Phase.Patch Q v) (r : R.J) (hr : r.val ∈ O.times)
    (hu : EqOn Q.u (P.u θ ∘ T.Y) O.O)

local notation "H" => P.setting θ
local notation "K" => T.K ∩ Q.level v

include hr hu in
theorem local_area (U : Set Model) (hm : MeasurableSet U) (hs : U ⊆ T.K ∩ C.e.target) :
    Q.area r.val v U = ((H).sectionMeasure r.val v).map T.read U := by
  let f := U.indicator (1 : Model → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hm
  have hs' : Function.support f ⊆ T.K ∩ C.e.target :=
    Set.support_indicator_subset.trans hs
  have he : Q.area r.val v U = ∫⁻ p in C.e.target, f p ∂Q.area r.val v := by
    unfold f
    rw [lintegral_indicator_one hm,Measure.restrict_apply hm,
      inter_eq_left.mpr (hs.trans inter_subset_right)]
  rw [he,← lintegral_indicator_one hm,lintegral_map hf T.measurable,
    integral_section P θ v T C r hr hu hf hs']
  refine (C.area_chart _ hf).trans ?_
  exact setLIntegral_congr_fun (C.spatialParam r.val).openY.measurableSet fun y hy =>
    indicator_of_mem (on_slice v C r hr hy) _

include hr hu in
theorem section_inside :
    (Q.area r.val v).restrict K =
      (((H).sectionMeasure r.val v).map T.read).restrict K := by
  let μ := Q.area r.val v
  let ν := ((H).sectionMeasure r.val v).map T.read
  have hk := T.level_compact Q v
  have h (z : Model) : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ B, MeasurableSet B → B ⊆ U →
      (μ.restrict K) B = (ν.restrict K) B := by
    by_cases hz : z ∈ K
    · obtain ⟨C,hC⟩ := Q.patch_at v ((Q.level_eq v).le hz.2).1
      refine ⟨C.e.target,C.e.open_target,hC,fun B hm hs => ?_⟩
      rw [Measure.restrict_apply hm,Measure.restrict_apply hm]
      exact local_area P θ v T C r hr hu _ (hm.inter hk.measurableSet)
        (fun _ hx => ⟨hx.2.1,hs hx.1⟩)
    · refine ⟨(K)ᶜ,hk.isClosed.isOpen_compl,hz,fun B hm hs => ?_⟩
      have he : B ∩ K = ∅ :=
        eq_empty_of_forall_notMem fun _ h => hs h.1 h.2
      rw [Measure.restrict_apply hm,Measure.restrict_apply hm,he,measure_empty,measure_empty]
  choose U ho hp he using h
  exact measure_ext_of_open_cover ho (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,hp x⟩) he

theorem area_empty (Q : Bel.Phase O) {s : ℝ} (hs : O.spatialSlice s = ∅) :
    Q.area s v = 0 := by
  rw [Bel.Phase.area,hs,Measure.restrict_empty,withDensity_zero_left,Measure.map_zero]

theorem area_time {s : ℝ} (hs : s ∉ O.times) : Q.area s v = 0 := by
  apply area_empty v Q
  exact eq_empty_of_forall_notMem fun _ h => hs (O.O_eq.le h).2

include T in
theorem area_reference {s : ℝ} (hs : s ∉ R.J.carrier) (Q : Bel.Phase O) :
    Q.area s v = 0 := by
  apply area_empty v Q
  refine eq_empty_of_forall_notMem fun x h => hs ?_
  exact (show R.τ (T.Y (s,x)) = s from T.clock (s,x) h) ▸ R.slab.values (T.Y (s,x))

theorem section_outside (hs : r.val ∉ O.times) :
    (((H).sectionMeasure r.val v).map T.read).restrict K = 0 := by
  rw [Measure.restrict_eq_zero,(H).sectionMeasure_eq r v,
    Measure.map_apply T.measurable (T.level_compact Q v).measurableSet,
    Measure.map_apply ((H).section_embedding r v).continuous.measurable
      (T.measurable (T.level_compact Q v).measurableSet)]
  have he : (H).sectionInclusion r v ⁻¹' (T.read ⁻¹' K) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => hs ?_
    have h : T.read x.val.val ∈ T.K := hx.1
    have ht : (T.read x.val.val).1 ∈ O.times := (O.O_eq.le (T.sub h)).2
    rwa [T.read_clock h,x.val.property] at ht
  rw [he,measure_empty]

include hu in
theorem section_area :
    (Q.area r.val v).restrict K =
      (((H).sectionMeasure r.val v).map T.read).restrict K := by
  by_cases hs : r.val ∈ O.times
  · exact section_inside P θ v T r hs hu
  · rw [area_time v hs,Measure.restrict_zero,section_outside P θ v T r hs]

end Curvature.Registration.UnitPhase.Face
