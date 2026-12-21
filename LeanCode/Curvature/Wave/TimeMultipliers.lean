import Curvature.Wave.TimeMultipliers.Fields

/-!
# Smooth dependence in spatial supremum norms

`st:fm020-2:time-multipliers`. Use the bound on the next time derivative
to prove continuity in the supremum norm over all spatial derivatives
through the specified order. Uniform continuity of the derivative curve
then differentiates in that norm. No completeness of the smooth subspace
is required for composition with a bounded linear operator.
-/

open Filter Set
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace Curvature.Wave

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {a : Point d → E}

namespace BoundedMixed

variable (h : BoundedMixed T a) (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))

include h hT ha in
theorem partial_bound (k : ℕ) (α : MultiIndex d) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖Mixed.derivs axis α (fun y => timePartial T k a (t,y)) x‖ ≤ M := by
  obtain ⟨M,hM⟩ := h (mixedIndex k α)
  refine ⟨M, fun t ht x => ?_⟩
  rw [mixedPartial_slice hT ha k α ht x]
  exact hM (t,x) ht

/-- Slice of the k-th time partial in the smooth bounded Cᵐ subspace.
The value outside the closed time interval is immaterial. -/
def curve (m k : ℕ) (t : ℝ) : smoothBounded d m E :=
  if ht : t ∈ Icc 0 T then
    smoothBounded.ofField m (smooth_slice (smooth_timePartial hT ha k) ht)
      (fun α => ⟨_,(h.partial_bound hT ha k α.val).choose_spec t ht⟩)
  else 0

theorem curve_apply (m k : ℕ) (ht : t ∈ Icc 0 T) (α : SpatialIndex d m) (x : Eucl d) :
    (h.curve hT ha m k t).val (α,x) = mixedPartial T (mixedIndex k α.val) a (t,x) := by
  rw [curve, dif_pos ht, smoothBounded.ofField_apply, mixedPartial_slice hT ha k _ ht]

theorem field_curve (m k : ℕ) (ht : t ∈ Icc 0 T) :
    smoothBounded.field (h.curve hT ha m k t) = fun x => timePartial T k a (t,x) := by
  rw [curve, dif_pos ht, smoothBounded.field_ofField]

theorem field_zero (m : ℕ) (ht : t ∈ Icc 0 T) :
    smoothBounded.field (h.curve hT ha m 0 t) = fun x => a (t,x) := by
  simp only [h.field_curve hT ha _ _ ht, timePartial, iteratedDerivWithin_zero]

theorem field_one (m : ℕ) (ht : t ∈ Icc 0 T) :
    smoothBounded.field (h.curve hT ha m 1 t) = fun x => dt T a (t,x) := by
  simp only [h.field_curve hT ha _ _ ht, timePartial, iteratedDerivWithin_one, dt]

theorem curve_norm_le (m k : ℕ) (ht : t ∈ Icc 0 T) {M : ℝ} :
    ‖h.curve hT ha m k t‖ ≤ M ↔
      ∀ (α : SpatialIndex d m) (x : Eucl d), ‖mixedPartial T (mixedIndex k α.val) a (t,x)‖ ≤ M := by
  rw [smoothBounded.norm_le, h.field_curve hT ha m k ht]
  simp only [mixedPartial_slice hT ha k _ ht]

theorem curve_bound (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖h.curve hT ha m k t‖ ≤ M := by
  let c (α : SpatialIndex d m) := (h.partial_bound hT ha k α.val).choose
  obtain ⟨M,hM⟩ := Finite.bddAbove_range c
  refine ⟨max M 0, le_max_right _ _, fun t ht => (smoothBounded.norm_le _).mpr ?_⟩
  intro α x
  rw [field_curve _ _ _ _ _ ht]
  exact ((h.partial_bound hT ha k α.val).choose_spec t ht x).trans
    ((hM (mem_range_self α)).trans (le_max_left _ _))

theorem curve_partial (m k : ℕ) (ht : t ∈ Icc 0 T) (p : SpatialIndex d m × Eucl d) :
    HasDerivWithinAt (fun s => (h.curve hT ha m k s).val p)
      ((h.curve hT ha m (k+1) t).val p) (Icc 0 T) t := by
  rcases p with ⟨α,x⟩
  rw [curve_apply _ _ _ _ _ ht]
  exact (mixedPartial_time hT ha k α.val ht x).congr_of_mem
    (fun s hs => h.curve_apply hT ha m k hs α x) ht

theorem curve_continuous (m k : ℕ) : ContinuousOn (h.curve hT ha m k) (Icc 0 T) := by
  obtain ⟨M,hM,hb⟩ := h.curve_bound hT ha m (k+1)
  apply LipschitzOnWith.continuousOn (K := ⟨M,hM⟩)
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro s hs t ht
  change ‖(h.curve hT ha m k s).val - (h.curve hT ha m k t).val‖ ≤ M * ‖s-t‖
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg _))).mpr fun p => ?_
  exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => (h.curve hT ha m (k+1) r).val p)
    (fun r hr => h.curve_partial hT ha m k hr p)
    (fun r hr => ((h.curve hT ha m (k+1) r).val.norm_coe_le_norm p).trans (hb r hr)) ht hs

theorem curve_derivative (m k : ℕ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (h.curve hT ha m k) (h.curve hT ha m (k+1) t) (Icc 0 T) t := by
  have hc : ContinuousOn (fun s => (h.curve hT ha m (k+1) s).val) (Icc 0 T) :=
    continuous_subtype_val.comp_continuousOn (h.curve_continuous hT ha m (k+1))
  have hd := hasDerivWithinAt_bounded (a := fun s => (h.curve hT ha m k s).val)
    (convex_Icc 0 T) hc (fun _ hs => h.curve_partial hT ha m k hs) ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  exact hd

theorem curve_jet (m : ℕ) : Time.IsJet (Icc 0 T) ⊤ (h.curve hT ha m 0) (h.curve hT ha m) :=
  ⟨fun _ _ => rfl, fun k _ => h.curve_continuous hT ha m k,
    fun k _ _ ht => h.curve_derivative hT ha m k ht⟩

end BoundedMixed

/-- The image curve is smooth in norm, with precisely the bounded linear
images of the time derivatives of the coefficient at every order. -/
theorem time_multipliers {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T)) (hb : BoundedMixed T a) {m : ℕ}
    (P : smoothBounded d m E →L[ℝ] Y) :
    ContDiffOn ℝ ∞ (fun t => P (hb.curve hT ha m 0 t)) (Icc 0 T) ∧
    ∀ k : ℕ, ∀ t ∈ Icc 0 T, iteratedDerivWithin k (fun s => P (hb.curve hT ha m 0 s))
      (Icc 0 T) t = P (hb.curve hT ha m k t) := by
  have h : Time.IsJet (Icc 0 T) ⊤ (fun t => P (hb.curve hT ha m 0 t))
      (fun k t => P (hb.curve hT ha m k t)) := by
    refine ⟨fun _ _ => rfl, fun k _ =>
      P.continuous.comp_continuousOn (hb.curve_continuous hT ha m k), ?_⟩
    intro k _ t ht
    exact P.hasFDerivAt.comp_hasDerivWithinAt t (hb.curve_derivative hT ha m k ht)
  exact ⟨(Time.contDiffOn_iff_jet (uniqueDiffOn_Icc hT)).mpr ⟨_,h⟩,
    fun k _ ht => (h.eq_iterated (uniqueDiffOn_Icc hT) k le_top ht).symm⟩

end Curvature.Wave
