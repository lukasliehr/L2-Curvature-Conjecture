import Curvature.Geometry.Time.Regularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Proper time and its inverse

For `st:fd010-1:normal-velocity`, the lapse is only continuous along a
fixed label. Restrict to a compact interval near each allowed time for
the fundamental theorem, including right and left derivatives. The
order isomorphism onto the image gives continuity of the inverse.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Temporal

variable {J : Time.Domain} {q : ℝ → ℝ} {a s : ℝ}

def properTime (q : ℝ → ℝ) (a s : ℝ) := ∫ u in a..s, q u

def properInverse (J : Time.Domain) (q : ℝ → ℝ) (a : ℝ) :=
  Function.invFunOn (properTime q a) J.carrier

structure PositiveRate (J : Time.Domain) (q : ℝ → ℝ) : Prop where
  continuous : ContinuousOn q J.carrier
  positive : ∀ s ∈ J.carrier, 0 < q s

private theorem segment_near (hs : s ∈ J.carrier) :
    ∃ b c, s ∈ Icc b c ∧ Icc b c ⊆ J.carrier ∧ Icc b c ∈ 𝓝[J.carrier] s := by
  let r : J := ⟨s,hs⟩
  have hl : ∃ b ∈ J.carrier, b ≤ s ∧ Ici b ∈ 𝓝[J.carrier] s := by
    by_cases h : r ∈ J.lowerEnd
    · exact ⟨s,hs,le_rfl,mem_of_superset self_mem_nhdsWithin ((J.mem_lowerEnd_iff r).mp h).2⟩
    obtain ⟨b,hb⟩ := (J.not_lowerEnd_iff r).mp h
    exact ⟨b,b.property,hb.le,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hb)⟩
  have hr : ∃ c ∈ J.carrier, s ≤ c ∧ Iic c ∈ 𝓝[J.carrier] s := by
    by_cases h : r ∈ J.upperEnd
    · exact ⟨s,hs,le_rfl,mem_of_superset self_mem_nhdsWithin ((J.mem_upperEnd_iff r).mp h).2⟩
    obtain ⟨c,hc⟩ := (J.not_upperEnd_iff r).mp h
    exact ⟨c,c.property,hc.le,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)⟩
  obtain ⟨b,hb,hb',hu⟩ := hl
  obtain ⟨c,hc,hc',hv⟩ := hr
  exact ⟨b,c,⟨hb',hc'⟩,J.connected.out hb hc,inter_mem hu hv⟩

namespace PositiveRate

variable (h : PositiveRate J q)

include h

theorem integrable (ha : a ∈ J.carrier) (hs : s ∈ J.carrier) :
    IntervalIntegrable q volume a s :=
  (h.continuous.mono (J.connected.uIcc_subset ha hs)).intervalIntegrable

theorem increment (ha : a ∈ J.carrier) (hs : s ∈ J.carrier) {r : ℝ} (hr : r ∈ J.carrier) :
    properTime q a r - properTime q a s = ∫ u in s..r, q u :=
  sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (h.integrable ha hs) (h.integrable hs hr)).symm

theorem derivative (ha : a ∈ J.carrier) (hs : s ∈ J.carrier) :
    HasDerivWithinAt (properTime q a) (q s) J.carrier s := by
  obtain ⟨b,c,hmem,hsub,hn⟩ := segment_near hs
  have hc := h.continuous.mono hsub
  letI : Fact (s ∈ Icc b c) := ⟨hmem⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc b c) (h.integrable ha hs)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
    (hc _ hmem)).mono_of_mem_nhdsWithin hn

theorem time_continuous (ha : a ∈ J.carrier) : ContinuousOn (properTime q a) J.carrier :=
  fun _ hs => (h.derivative ha hs).continuousWithinAt

theorem strictMono (ha : a ∈ J.carrier) : StrictMonoOn (properTime q a) J.carrier := by
  apply strictMonoOn_of_deriv_pos J.connected.convex (h.time_continuous ha)
  intro s hs
  rw [((h.derivative ha (interior_subset hs)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hs)).deriv]
  exact h.positive _ (interior_subset hs)

theorem interval (ha : a ∈ J.carrier) : (properTime q a '' J.carrier).OrdConnected :=
  (J.connected.isPreconnected.image _ (h.time_continuous ha)).ordConnected

def domain (h : PositiveRate J q) (ha : a ∈ J.carrier) : Time.Domain where
  carrier := properTime q a '' J.carrier
  connected := h.interval ha
  proper := by
    obtain ⟨b,hb,c,hc,hlt⟩ := J.proper
    exact ⟨_,mem_image_of_mem _ hb,_,mem_image_of_mem _ hc,h.strictMono ha hb hc hlt⟩

theorem inverse_time (ha : a ∈ J.carrier) (hs : s ∈ J.carrier) :
    properInverse J q a (properTime q a s) = s :=
  (h.strictMono ha).injOn.leftInvOn_invFunOn hs

theorem inverse_continuous (ha : a ∈ J.carrier) :
    ContinuousOn (properInverse J q a) (properTime q a '' J.carrier) := by
  letI : J.carrier.OrdConnected := J.connected
  letI : (properTime q a '' J.carrier).OrdConnected := h.interval ha
  let e := (h.strictMono ha).orderIso _ _
  rw [continuousOn_iff_continuous_restrict]
  apply (continuous_subtype_val.comp e.symm.continuous).congr
  intro r
  obtain ⟨u,rfl⟩ := e.surjective r
  rw [Function.comp_apply,e.symm_apply_apply]
  exact (h.inverse_time ha u.property).symm

theorem inverse_deriv (ha : a ∈ J.carrier) (hs : s ∈ J.carrier) :
    HasDerivWithinAt (properInverse J q a) (q s)⁻¹
      (properTime q a '' J.carrier) (properTime q a s) := by
  let f := properTime q a
  let g := properInverse J q a
  let B := f '' J.carrier
  have hm : MapsTo g B J.carrier := fun _ hy => (Function.invFunOn_pos hy).1
  have hy : f s ∈ B := mem_image_of_mem _ hs
  have he : f ∘ g =ᶠ[𝓝[B] f s] id :=
    by filter_upwards [self_mem_nhdsWithin] with _ hr using (Function.invFunOn_pos hr).2
  have hd : HasDerivWithinAt f (q s) J.carrier (g (f s)) := by
    rw [show g (f s) = s from h.inverse_time ha hs]
    exact h.derivative ha hs
  have hi := (h.inverse_continuous ha _ hy).tendsto_nhdsWithin hm
  have hinv := hd.hasFDerivWithinAt.of_comp_of_leftInverse hi
    (hasFDerivWithinAt_id _ _) he (f'symm := ContinuousLinearMap.toSpanSingleton ℝ (q s)⁻¹)
    (by intro u; simp [(h.positive _ hs).ne']) hy
  simpa using hinv.hasDerivWithinAt

theorem reparametrize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : a ∈ J.carrier) (hs : s ∈ J.carrier) {f : ℝ → E} {v : E}
    (hd : HasDerivWithinAt f v J.carrier s) :
    HasDerivWithinAt (f ∘ properInverse J q a) ((q s)⁻¹ • v)
      (properTime q a '' J.carrier) (properTime q a s) := by
  have hd' : HasDerivWithinAt f v J.carrier (properInverse J q a (properTime q a s)) := by
    rw [h.inverse_time ha hs]
    exact hd
  exact hd'.scomp _ (h.inverse_deriv ha hs) fun _ hy => (Function.invFunOn_pos hy).1

end PositiveRate
end Curvature.Temporal
