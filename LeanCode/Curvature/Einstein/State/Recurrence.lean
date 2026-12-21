import Curvature.Einstein.State.Limit.Bounds
import Curvature.Wave.Background.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar recurrences for the derivative-state iteration

For `st:fd029-3:iteration-bounds`, the low-order bound uses both signs
of the time parameter. At higher order compare the primitive directly
with the exponential barrier. This argument includes zero initial data
and does not change the common time.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.Recurrence

variable {T t a c d L I₂ b X Y : ℝ} {u w : ℝ → ℝ}

theorem growth (hc : 0 ≤ c) (hu : ContinuousOn u (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, u t ≤ a + c * ∫ r in (0:ℝ)..t, u r + w r)
    (hb : ∀ t ∈ Icc 0 T, w t ≤ a * Real.exp (2*c*t)) (ht : t ∈ Icc 0 T) :
    u t ≤ a * Real.exp (2*c*t) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa using he 0 ht
  have hT := h.trans_le ht.2
  obtain ⟨_,hprim⟩ := Wave.continuous_primitive hT (hu.add hw)
  let H := fun s => a + c * ∫ r in (0:ℝ)..s, u r + w r
  let B := fun s => a * Real.exp (2*c*s)
  let D := fun s => Real.exp (-c*s) * (H s - B s)
  let R := fun s => Real.exp (-c*s) * c * ((u s - H s) + (w s - B s))
  have hd (s) (hs : s ∈ Icc 0 T) : HasDerivWithinAt D (R s) (Icc 0 T) s := by
    have hh := ((hprim s hs).const_mul c).const_add a
    have h₁ := ((hasDerivAt_id' s).const_mul (-c)).exp
    have h₂ := (((hasDerivAt_id' s).const_mul (2*c)).exp).const_mul a
    convert! h₁.hasDerivWithinAt.mul (hh.sub h₂.hasDerivWithinAt) using 1
    unfold R H B
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have ha : AntitoneOn D (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableWithinAt.mono interior_subset) ?_
    intro s hs
    have hD := (hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
    rw [hD.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hc)
      (add_nonpos (sub_nonpos.mpr (he s (interior_subset hs)))
        (sub_nonpos.mpr (hb s (interior_subset hs))))
  have h₀ : D 0 = 0 := by simp [D,H,B]
  have hR : D t ≤ 0 := (ha (left_mem_Icc.mpr hT.le) ht ht.1).trans_eq h₀
  exact (he t ht).trans (sub_nonpos.mp (nonpos_of_mul_nonpos_right hR (Real.exp_pos _)))

theorem contraction (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : T*b ≤ 1/4)
    (he : X ≤ T*b*(X+Y)) : X ≤ Y/3 := by
  have h := he.trans (mul_le_mul_of_nonneg_right hc (add_nonneg hX hY))
  linarith

theorem sign_mem {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (ht : t ∈ Icc 0 T) :
    σ*t ∈ Icc (-T) T := by
  rcases hσ with rfl|rfl <;> constructor <;> linarith [ht.1,ht.2]

theorem sign_continuous {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (hu : ContinuousOn u (Icc (-T) T)) :
    ContinuousOn (fun s => u (σ*s)) (Icc 0 T) :=
  hu.comp (continuous_const.mul continuous_id).continuousOn (fun _ hs => sign_mem hσ hs)

theorem low_bound (hT : 0 ≤ T) (hd : 1 ≤ d) (hI : 0 ≤ I₂) (hL : L = 2*d*I₂+1)
    (hc : 0 ≤ c) (hs : T*c ≤ 1/8)
    (hu : ContinuousOn u (Icc (-T) T)) (hw : ContinuousOn w (Icc (-T) T))
    (he : ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T,
      u (σ*t) ≤ d*I₂ + c * ∫ r in (0:ℝ)..t, u (σ*r) + w (σ*r))
    (hb : ∀ t ∈ Icc (-T) T, w t ≤ L) :
    sSup (u '' Icc (-T) T) ≤ L := by
  let A := sSup (u '' Icc (-T) T)
  have hk := isCompact_Icc.image_of_continuousOn hu
  have ha (t) (ht : t ∈ Icc (-T) T) : u t ≤ A := le_csSup hk.bddAbove (mem_image_of_mem _ ht)
  by_contra! h
  have hl : 0 ≤ L := by rw [hL]; have := zero_lt_one.trans_le hd; positivity
  have hn : 0 ≤ A+L := add_nonneg (hl.trans h.le) hl
  have upper (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      u (σ*t) ≤ d*I₂ + (A+L)/8 := by
    have hr := ((sign_continuous hσ hu).add (sign_continuous hσ hw)).mono
      (Icc_subset_Icc_right ht.2)
    have hbound := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hr.intervalIntegrable_of_Icc ht.1) ((continuousOn_const (c := A+L)).intervalIntegrable_of_Icc ht.1)
      (fun r hr => add_le_add (ha _ (sign_mem hσ (Icc_subset_Icc_right ht.2 hr)))
        (hb _ (sign_mem hσ (Icc_subset_Icc_right ht.2 hr))))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hbound
    refine (he σ hσ t ht).trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left hbound hc).trans ?_) _)
    rw [← mul_assoc,mul_comm c t]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ht.2 hc).trans hs) hn).trans_eq (by ring)
  obtain ⟨r,hr,heq⟩ := hk.sSup_mem ((nonempty_Icc.mpr (neg_le_self hT)).image _)
  have hA : A ≤ d*I₂ + (A+L)/8 := by
    change u r = A at heq
    refine heq.ge.trans ?_
    rcases le_total 0 r with h|h
    · simpa only [one_mul] using upper 1 (.inr rfl) r ⟨h,hr.2⟩
    · simpa only [neg_one_mul,neg_neg] using upper (-1) (.inl rfl) (-r)
        ⟨neg_nonneg.mpr h,neg_le.mpr hr.1⟩
  change L < A at h
  linarith

end Curvature.Einstein.Iteration.Recurrence
