import Curvature.Exterior.ScaledPhase.Coefficients
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Position and momentum bounds along physical rays

For `st:fd094-2:physical-rays`, speed controls each available segment
ending at the prescribed position. Continuous induction controls the
momentum using the force bound only inside the open momentum shell.
-/

open Filter Metric Set
open scoped Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.PhysicalRays

open Angular (Sphere Space)
open ScaledPhase (D B M)

variable {Λ R R₀ S s v L ε C : ℝ} {d : ScaledPhase Λ R R₀ S}
    {Y : Space} {X P : ℝ → Space}

/-- Scalar mean value in the direction of the increment. No derivative
at a time face is required, even when the interval is a singleton. -/
theorem increment {a b : ℝ} {F : ℝ → Space} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ z, HasDerivAt F z t ∧ ‖z‖ ≤ C) :
    ‖F b - F a‖ ≤ C * (b-a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let u := F b - F a
  by_cases hu : u = 0
  · exact (norm_eq_zero.mpr hu).trans_le (mul_nonneg hC (sub_nonneg.mpr hab.le))
  have h (t) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun r => ⟪u,F r⟫) ⟪u,deriv F t⟫ t := by
    obtain ⟨z,hz,_⟩ := hd t ht
    rw [hz.deriv]
    simpa using (hasDerivAt_const t u).inner ℝ hz
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun r => ⟪u,F r⟫)
    (fun r => ⟪u,deriv F r⟫) hab (continuousOn_const.inner hc) h
  obtain ⟨z,hz,hb⟩ := hd t ht
  rw [hz.deriv, ← inner_sub_right, show F b - F a = u from rfl, real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
  change ‖u‖ * ‖u‖ ≤ ‖u‖ * (C * (b-a))
  rw [← sq, ← mul_assoc, ← div_le_iff₀ (sub_pos.mpr hab), ← he]
  exact (real_inner_le_norm u z).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem displacement (hs : s ∈ d.J) (hΛ : √Λ/R < 1/16) (hv : v ∈ Icc 0 s)
    (hX : ContinuousOn X (Icc v s)) (hend : X s = Y)
    (hd : ∀ u ∈ Ioo v s, ∃ z, HasDerivAt X z u ∧ ‖z‖ ≤ √Λ) :
    ‖X v - Y‖ ≤ √Λ * (s-v) ∧ ‖X v - Y‖ < 1/16 := by
  have h := increment hv.2 (Real.sqrt_nonneg _) hX hd
  rw [hend, norm_sub_rev] at h
  refine ⟨h, h.trans_lt (lt_of_le_of_lt ?_ hΛ)⟩
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ hv.1).trans (d.time_le hs))
    (Real.sqrt_nonneg _)

def positionBuffer : Set Space := {Z | 11/16 ≤ ‖Z‖ ∧ ‖Z‖ ≤ 41/16}

theorem compact_buffer : IsCompact positionBuffer :=
  (isCompact_closedBall (0 : Space) (41/16)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
      continuous_const)) (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)

theorem buffer_subset : positionBuffer ⊆ D := fun _ hz =>
  ⟨lt_of_lt_of_le (by norm_num) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩

theorem mem_buffer {Z : Space} (hY : Y ∈ B) (hz : ‖Z-Y‖ < 1/16) : Z ∈ positionBuffer := by
  have h := abs_lt.mp ((abs_norm_sub_norm_le Z Y).trans_lt hz)
  exact ⟨by linarith only [h.1,hY.1], by linarith only [h.2,hY.2]⟩

theorem initial_radius (hR : R₀ < R/2) (hpos : 0 < R) (hz : X 0 ∈ positionBuffer) :
    R₀ < R * ‖X 0‖ := by
  refine hR.trans ?_
  rw [← mul_one_div]
  exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (by norm_num) hz.1) hpos

private theorem shell (w : Sphere) {Q : Space} (hq : ‖Q - w.val‖ ≤ 1/4) :
    3/4 ≤ ‖Q‖ ∧ ‖Q‖ ≤ 5/4 := by
  have h := abs_le.mp ((abs_norm_sub_norm_le Q w.val).trans hq)
  rw [norm_eq_of_mem_sphere w] at h
  constructor <;> linarith

/-- The closed estimate implies strict membership in the open shell.
This gives a right neighbourhood for the next increment, also for zero force. -/
theorem momentum (hs : s ≤ 1) (hC : 0 ≤ C) (hsmall : C ≤ 1/4) (w : Sphere)
    (hP : ContinuousOn P (Icc 0 s)) (hinit : P 0 = w.val)
    (hd : ∀ t ∈ Ioo 0 s, P t ∈ M → ∃ z, HasDerivAt P z t ∧ ‖z‖ ≤ C) :
    ∀ v ∈ Icc 0 s, ‖P v - w.val‖ ≤ C*v ∧ 3/4 ≤ ‖P v‖ ∧ ‖P v‖ ≤ 5/4 := by
  let A := {t | ‖P t - w.val‖ ≤ C*t}
  have hcl : IsClosed (A ∩ Icc 0 s) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (hP.sub continuousOn_const).norm
      (continuousOn_const.mul continuousOn_id)
  have hbound {t : ℝ} (ht : t ≤ s) (h : t ∈ A) : 3/4 ≤ ‖P t‖ ∧ ‖P t‖ ≤ 5/4 :=
    shell w (le_trans h ((mul_le_of_le_one_right hC (ht.trans hs)).trans hsmall))
  have hall : Icc 0 s ⊆ A := by
    apply hcl.Icc_subset_of_forall_mem_nhdsWithin (by simp [A,hinit])
    rintro t ⟨ha,h₀,ht⟩
    have hb := hbound ht.le ha
    have hm : P t ∈ M := ⟨lt_of_lt_of_le (by norm_num) hb.1, lt_of_le_of_lt hb.2 (by norm_num)⟩
    have hn : P ⁻¹' M ∈ 𝓝[>] t := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT ht]
      have hsub : Ioc t s ⊆ Icc 0 s := fun _ hu => ⟨h₀.trans hu.1.le, hu.2⟩
      exact ((hP t ⟨h₀,ht.le⟩).mono hsub) (ScaledPhase.open_M.mem_nhds hm)
    obtain ⟨b,hb,hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht).mp hn
    refine (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht).mpr ⟨b,hb,fun r hr => ?_⟩
    have hrs := hr.2.trans_le hb.2
    have hi := increment hr.1.le hC (hP.mono (Icc_subset_Icc h₀ hrs.le)) (fun u hu =>
      hd u ⟨h₀.trans_lt hu.1,hu.2.trans hrs⟩ (hsub ⟨hu.1,hu.2.trans hr.2⟩))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P t) _).trans
      ((add_le_add hi ha).trans_eq (by ring))
  exact fun _ hv => ⟨hall hv, hbound hv.2 (hall hv)⟩

theorem bounds (hs : s ∈ d.J) (hR : R₀ < R/2) (hΛ : √Λ/R < 1/16)
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (hsmall : L*ε ≤ 1/4)
    (hW : ∀ v ∈ d.J, ∀ Z ∈ D, ∀ Q ∈ M, ‖d.W v Z Q‖ ≤ L*ε)
    (hY : Y ∈ B) (w : Sphere) (hX : ContinuousOn X (Icc 0 s)) (hP : ContinuousOn P (Icc 0 s))
    (hend : X s = Y) (hne : ∀ v ∈ Icc 0 s, P v ≠ 0)
    (hinit : R₀ < R * ‖X 0‖ → P 0 = w.val)
    (hd : ∀ v ∈ Ioo 0 s, HasDerivAt X (d.V v (X v) (P v)) v ∧
      HasDerivAt P (d.W v (X v) (P v)) v) :
    P 0 = w.val ∧ R₀ < R * ‖X 0‖ ∧
    ∀ v ∈ Icc 0 s, X v ∈ D ∧ ‖P v - w.val‖ ≤ L*ε*v ∧ 3/4 ≤ ‖P v‖ ∧ ‖P v‖ ≤ 5/4 := by
  have hJ : Ioo 0 s ⊆ d.J := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  have hx (v) (hv : v ∈ Icc 0 s) : X v ∈ positionBuffer := by
    refine mem_buffer hY (displacement hs hΛ hv (hX.mono (Icc_subset_Icc_left hv.1)) hend ?_).2
    intro u hu
    have h := Ioo_subset_Ioo_left hv.1 hu
    exact ⟨_,(hd u h).1,d.speed (hJ h) _ (hne _ (Ioo_subset_Icc_self h))⟩
  have hr := initial_radius hR d.scale_pos (hx 0 (left_mem_Icc.mpr hs.1))
  have hs' : s ≤ 1 := (d.time_le hs).trans (div_le_self zero_le_one d.scale)
  have hp := momentum hs' (mul_nonneg (zero_le_one.trans hL) hε) hsmall w hP (hinit hr)
    (fun t ht hm => ⟨_,(hd _ ht).2,hW _ (hJ ht) _
      (buffer_subset (hx _ (Ioo_subset_Icc_self ht))) _ hm⟩)
  exact ⟨hinit hr, hr, fun v hv => ⟨buffer_subset (hx v hv),hp v hv⟩⟩

end Curvature.Exterior.PhysicalRays
