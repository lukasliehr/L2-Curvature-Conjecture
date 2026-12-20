import Curvature.Wave.System.Basic

/-!
# Geometry of the propagation cone

Definition 18.5 (`st:wave:system-setting`). Simultaneously contracting time
and the spatial displacement towards the initial centre approximates every
point of the closed cone, including a vertex with zero spatial radius.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Curvature.Wave

variable {d : ℕ} {T R R' v t : ℝ} {x₀ x : Eucl d} {p : Point d}

theorem mem_cone_iff : (t, x) ∈ cone T R v x₀ ↔ t ∈ Icc 0 T ∧ x ∈ ball x₀ (R - v * t) := by
  simp only [cone, mem_setOf_eq, mem_ball, dist_eq_norm]

theorem mem_closedCone_iff :
    (t, x) ∈ closedCone T R v x₀ ↔ t ∈ Icc 0 T ∧ x ∈ closedBall x₀ (R - v * t) := by
  simp only [closedCone, mem_setOf_eq, mem_closedBall, dist_eq_norm]

theorem cone_subset_closedCone : cone T R v x₀ ⊆ closedCone T R v x₀ :=
  fun _ hp => ⟨hp.1, hp.2.le⟩

theorem closedCone_subset_cone (hr : R' < R) : closedCone T R' v x₀ ⊆ cone T R v x₀ :=
  fun _ hp => ⟨hp.1, hp.2.trans_lt (sub_lt_sub_right hr _)⟩

theorem exists_smaller_cone (hv : 0 ≤ v) (hp : p ∈ cone T R v x₀) :
    ∃ R', 0 < R' ∧ R' < R ∧ p ∈ cone T R' v x₀ ∧ closedCone T R' v x₀ ⊆ cone T R v x₀ := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_sub_iff_add_lt.mp hp.2)
  exact ⟨r, (add_nonneg (norm_nonneg _) (mul_nonneg hv hp.1.1)).trans_lt hr, hr',
    ⟨hp.1, lt_sub_iff_add_lt.mpr hr⟩, closedCone_subset_cone hr'⟩

theorem relOpen_cone (T R v : ℝ) (x₀ : Eucl d) : RelOpen T (cone T R v x₀) :=
  ⟨{p | ‖p.2 - x₀‖ < R - v * p.1}, isOpen_lt (by fun_prop) (by fun_prop), rfl⟩

theorem isClosed_closedCone (T R v : ℝ) (x₀ : Eucl d) : IsClosed (closedCone T R v x₀) := by
  change IsClosed (Prod.fst ⁻¹' Icc (0 : ℝ) T ∩ {p : Point d | ‖p.2 - x₀‖ ≤ R - v * p.1})
  exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem closedCone_subset_cylinder (hv : 0 ≤ v) :
    closedCone T R v x₀ ⊆ Icc 0 T ×ˢ closedBall x₀ R := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  exact hp.2.trans (sub_le_self _ (mul_nonneg hv hp.1.1))

theorem isCompact_closedCone (T R : ℝ) (hv : 0 ≤ v) (x₀ : Eucl d) :
    IsCompact (closedCone T R v x₀) :=
  (isCompact_Icc.prod (isCompact_closedBall x₀ R)).of_isClosed_subset
    (isClosed_closedCone T R v x₀) (closedCone_subset_cylinder hv)

theorem initial_mem_cone (hT : 0 ≤ T) (hR : 0 < R) (v : ℝ) (x₀ : Eucl d) :
    (0, x₀) ∈ cone T R v x₀ := by
  rw [mem_cone_iff]
  exact ⟨⟨le_rfl, hT⟩, by simpa using hR⟩

theorem cone_radius_pos (hp : p ∈ cone T R v x₀) : 0 < R - v * p.1 :=
  (norm_nonneg _).trans_lt hp.2

theorem cone_zero_speed (T R : ℝ) (x₀ : Eucl d) :
    cone T R 0 x₀ = Icc 0 T ×ˢ ball x₀ R := by
  ext ⟨t, x⟩
  simp only [mem_cone_iff, mem_prod, zero_mul, sub_zero]

theorem closedCone_zero_speed (T R : ℝ) (x₀ : Eucl d) :
    closedCone T R 0 x₀ = Icc 0 T ×ˢ closedBall x₀ R := by
  ext ⟨t, x⟩
  simp only [mem_closedCone_iff, mem_prod, zero_mul, sub_zero]

theorem cone_slice_empty (hr : R - v * t ≤ 0) : {x | (t, x) ∈ cone T R v x₀} = ∅ := by
  ext x
  exact iff_of_false (fun h => hr.not_gt (cone_radius_pos h)) (notMem_empty _)

theorem closedCone_tip (ht : t ∈ Icc 0 T) (hr : R - v * t = 0) :
    {x | (t, x) ∈ closedCone T R v x₀} = {x₀} := by
  ext x
  simp [mem_closedCone_iff, ht, hr]

/-- Simultaneous scaling also covers the point with `R - v * t = 0`. -/
theorem closure_cone (T : ℝ) (hR : 0 < R) (v : ℝ) (x₀ : Eucl d) :
    closure (cone T R v x₀) = closedCone T R v x₀ := by
  refine subset_antisymm (closure_minimal cone_subset_closedCone
    (isClosed_closedCone T R v x₀)) ?_
  intro p hp
  let c (s : ℝ) : Point d := (s * p.1, s • (p.2 - x₀) + x₀)
  have hc : Continuous c := by unfold c; fun_prop
  have ht : Tendsto c (𝓝[<] 1) (𝓝 p) := by
    have he : c 1 = p := by simp [c]
    rw [← he]
    exact hc.continuousWithinAt
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have h₀ := hs.1
  have h₁ := hs.2
  change s * p.1 ∈ Icc 0 T ∧ ‖s • (p.2 - x₀) + x₀ - x₀‖ < R - v * (s * p.1)
  refine ⟨⟨mul_nonneg h₀.le hp.1.1, (mul_le_of_le_one_left hp.1.1 h₁.le).trans hp.1.2⟩, ?_⟩
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos h₀]
  calc
    _ ≤ s * (R - v * p.1) := mul_le_mul_of_nonneg_left hp.2 h₀.le
    _ = s * R - v * (s * p.1) := by ring
    _ < _ := sub_lt_sub_right (mul_lt_of_lt_one_left hR h₁) _

end Curvature.Wave
