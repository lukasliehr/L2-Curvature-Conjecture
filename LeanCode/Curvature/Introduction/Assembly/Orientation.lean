import Curvature.Einstein.Cap.Local.Orientation
import Curvature.Geometry.Temporal.Orientation

/-!
# Independently supplied time orientations

Definition 1.11(1) (`st:zp-s001:comparison`). The future causal cone of
a time orientation consists of the nonzero causal vectors that have
negative product with a future timelike vector. Equality with the
causal cone of a clock determines the orientation.
-/

open Set Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M}

/-- The future causal cone of a time orientation. -/
def DivCurl.TimeOrientation.CausalFuture (o : DivCurl.TimeOrientation I g) (p : M)
    (v : TangentSpace I p) : Prop :=
  v ≠ 0 ∧ g p v v ≤ 0 ∧ ∃ w, o.future p w ∧ g p w v < 0

namespace Coarea.TemporalSlab

variable (h : TemporalSlab (V := V) I g J t P j) {p : M} {v w : TangentSpace I p}
include h

private theorem causal_pair_neg (hw : Timelike g w) (hw' : 0 < mvfderiv I t p w)
    (hc : g p v v ≤ 0) (hv : 0 < mvfderiv I t p v) : g p w v < 0 := by
  let a := mvfderiv I t p w
  let b := mvfderiv I t p v
  let Q := b • w - a • v
  have hQ : mvfderiv I t p Q = 0 := by
    unfold Q a b
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  by_contra! hvs
  have hs := h.metric.symm p v w
  have h₁ : g p Q Q = b * (b * g p w w) - 2 * (a * b * g p w v) + a * (a * g p v v) := by
    unfold Q
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    rw [hs]
    ring
  have h₂ : b * (b * g p w w) < 0 := mul_neg_of_pos_of_neg hv (mul_neg_of_pos_of_neg hv hw)
  have h₃ : 0 ≤ a * b * g p w v := mul_nonneg (mul_pos hw' hv).le hvs
  have h₄ : a * (a * g p v v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw'.le (mul_nonpos_of_nonneg_of_nonpos hw'.le hc)
  linarith [h.kernel_nonneg hQ]

/-- A nonzero causal vector is future for the clock when it has negative
product with one future timelike vector. -/
theorem causal_pair_iff (hw : Timelike g w) (hw' : 0 < mvfderiv I t p w) (hn : v ≠ 0)
    (hc : g p v v ≤ 0) : g p w v < 0 ↔ 0 < mvfderiv I t p v := by
  refine ⟨fun hv => ?_,h.causal_pair_neg hw hw' hc⟩
  rcases lt_trichotomy (mvfderiv I t p v) 0 with hd | hd | hd
  · have hm := h.causal_pair_neg (v := -v) hw hw' (by simpa using hc) (by
      rw [map_neg]
      exact neg_pos.mpr hd)
    rw [map_neg] at hm
    exact (hv.not_gt (neg_neg_iff_pos.mp hm)).elim
  · exact (hc.not_gt (h.spatial_positive hd hn)).elim
  · exact hd

/-- An independent orientation with the causal cone of the clock is the
orientation of the clock, and conversely. -/
theorem causalFuture_iff (o : DivCurl.TimeOrientation I g) :
    (∀ (p : M) (v : TangentSpace I p), o.CausalFuture p v ↔
      v ≠ 0 ∧ g p v v ≤ 0 ∧ g p (-gradient I g t p) v < 0) ↔ o = h.orientation := by
  constructor
  · intro H
    have he : o.future = h.orientation.future := by
      funext p v
      refine propext ⟨fun hv => ?_,fun hv => ?_⟩
      · have ht := ((DivCurl.TimeOrientation.future_iff_reference h.metric hv v).mp hv).1
        have hn : v ≠ 0 := fun h₀ => by
          rw [Timelike,h₀,map_zero] at ht
          exact lt_irrefl _ ht
        exact ⟨ht,((H p v).mp ⟨hn,ht.le,v,hv,ht⟩).2.2⟩
      · have hn : v ≠ 0 := fun h₀ => by
          have ht := hv.1
          rw [Timelike,h₀,map_zero] at ht
          exact lt_irrefl _ ht
        obtain ⟨_,_,w,hw,hp⟩ := (H p v).mpr ⟨hn,hv.1.le,hv.2⟩
        refine (DivCurl.TimeOrientation.future_iff_reference h.metric hw v).mpr ⟨hv.1,?_⟩
        rwa [h.metric.symm p v w]
    obtain ⟨f,hf⟩ := o
    obtain rfl : f = h.orientation.future := he
    rfl
  · rintro rfl p v
    refine and_congr_right fun hn => and_congr_right fun hc => ?_
    rw [h.clock_cone_iff_dt_pos]
    constructor
    · rintro ⟨w,hw,hp⟩
      have hw' := (h.future_iff_dt_pos p w).mp hw
      exact (h.causal_pair_iff hw'.1 hw'.2 hn hc).mp hp
    · intro hv
      exact ⟨_,h.negative_gradient_future p,(h.clock_cone_iff_dt_pos v).mpr hv⟩

end Coarea.TemporalSlab
end Curvature
