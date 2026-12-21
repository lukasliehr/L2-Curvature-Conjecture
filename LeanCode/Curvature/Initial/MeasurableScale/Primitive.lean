import Curvature.Initial.MeasurableScale.Integer
import Curvature.Initial.ProductTrace.Slices

/-!
# Identification of the Sobolev primitive

The integration-of-slices formula used in `st:initial-dyadic:trace`
identifies the integral in physical L². Injectivity lifts the identity
to order m, so the fundamental theorem of calculus applies at either
end of the closed strip as well. This proves the time step in
`st:fm061-1:measurable-scale`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.MeasurableScale
open Parabolic.Graph (Label Plane)
open Continuity (times box)
open Sobolev (L2Class)
open Fourier.TimeSlices (length primitive)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} {r t : ℝ} {p : Label → E}

theorem Data.slab (h : Data r p) (l : Word) :
    MemLp (jet r p l) 2 (ProductTrace.slab (-2) r) := by
  have he := h.square l
  rw [box_product,← Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  exact he

theorem Data.classical (h : Data r p) (l : Word) (y : Plane) :
    Time.IsJet (times r) ⊤ (fun t => jet r p l (t,y))
      (fun n t => jet r p (temporal n l) (t,y)) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro j _ t ht
    exact (h.slice_time _ ht y).continuousWithinAt
  · intro j _ t ht
    rw [temporal_succ]
    exact h.slice_time _ ht y

namespace Model
variable (M : Model E V m) (h : Data r p)

theorem integrable (l : Word) (ht : t ∈ times r) :
    IntervalIntegrable (M.path h l) volume (-2) t := by
  have ha : (-2:ℝ) ∈ times r := left_mem_Icc.mpr h.lower.le
  exact ((M.continuous h l).mono (uIcc_subset_Icc ha ht)).intervalIntegrable

variable [FiniteDimensional ℝ E] [CompleteSpace V]

theorem primitive_eq (l : Word) (ht : t ∈ times r) :
    M.path h l t - M.path h l (-2) = ∫ s in (-2:ℝ)..t, M.path h (none :: l) s := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v : ℝ → L2Class 2 E := M.phys ∘ M.path h (none :: l)
  have hc : ContinuousOn v (times r) :=
    M.phys.continuous.comp_continuousOn (M.continuous h _)
  have hv : Integrable v (length (-2) r) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hw : ∀ᵐ s ∂length (-2) r, ⇑(v s) =ᵐ[volume] fun y => jet r p (none :: l) (s,y) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs =>
      M.represents h _ (Ioo_subset_Icc_self hs)
  have he := ProductTrace.primitive_value (h.slab (none :: l)) hv hw ht
  have ha : (-2:ℝ) ∈ times r := left_mem_Icc.mpr h.lower.le
  apply M.injective
  rw [map_sub,← M.phys.intervalIntegral_comp_comm (M.integrable h _ ht)]
  change M.phys (M.path h l t) - M.phys (M.path h l (-2)) = primitive (-2) v t
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (M.phys (M.path h l t)) (M.phys (M.path h l (-2))),
    M.represents h l ht,M.represents h l ha,he] with y hy ht' ha' hI
  rw [hy,Pi.sub_apply,ht',ha',hI.2]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (f := fun s => jet r p l (s,y)) ?_ ?_ hI.1).symm
  · exact ((h.classical l y).continuous 0 le_top).mono (Icc_subset_Icc_right ht.2)
  · intro s hs
    have hs' : s ∈ Ioo (-2:ℝ) r := Ioo_subset_Ioo_right ht.2 hs
    exact (h.slice_time l (Ioo_subset_Icc_self hs') y).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)

theorem derivative (l : Word) (ht : t ∈ times r) :
    HasDerivWithinAt (M.path h l) (M.path h (none :: l) t) (times r) t := by
  letI : Fact (t ∈ Icc (-2:ℝ) r) := ⟨ht⟩
  have hc := M.continuous h (none :: l)
  have hd := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc (-2:ℝ) r) (M.integrable h (none :: l) ht)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  have he (s) (hs : s ∈ times r) := sub_eq_iff_eq_add.mp (M.primitive_eq h l hs)
  exact (hd.add_const (M.path h l (-2))).congr he (he _ ht)

theorem time_jet (l : Word) :
    Time.IsJet (times r) ⊤ (M.path h l) (fun n => M.path h (temporal n l)) := by
  refine ⟨fun _ _ => rfl,fun _ _ => M.continuous h _,?_⟩
  intro n _ s hs
  rw [temporal_succ]
  exact M.derivative h _ hs

theorem smooth (l : Word) : ContDiffOn ℝ ∞ (M.path h l) (times r) :=
  (Time.contDiffOn_iff_jet (r := ⊤) (uniqueDiffOn_Icc h.lower)).mpr ⟨_,M.time_jet h l⟩

theorem iterated (l : Word) (n : ℕ) (ht : t ∈ times r) :
    ⇑(M.phys (iteratedDerivWithin n (M.path h l) (times r) t)) =ᵐ[volume]
      (fun y => iteratedDerivWithin n (fun s => jet r p l (s,y)) (times r) t) := by
  have he := (M.time_jet h l).eq_iterated (uniqueDiffOn_Icc h.lower) n le_top ht
  rw [← he]
  exact (M.represents h (temporal n l) ht).trans (.of_forall fun y =>
    (h.classical l y).eq_iterated (uniqueDiffOn_Icc h.lower) n le_top ht)

theorem bounded (l : Word) (n : ℕ) :
    ∃ B : ℝ, ∀ t ∈ times r, ‖iteratedDerivWithin n (M.path h l) (times r) t‖ ≤ B :=
  isCompact_Icc.exists_bound_of_continuousOn
    ((M.smooth h l).continuousOn_iteratedDerivWithin
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) (uniqueDiffOn_Icc h.lower))

end Model
end Curvature.Initial.MeasurableScale
