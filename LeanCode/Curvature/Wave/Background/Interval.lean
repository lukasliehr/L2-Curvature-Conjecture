import Curvature.Analysis.CurveIntegral
import Curvature.Analysis.Leibniz
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Interval calculus for wave energy

Part 4, Remark 18.1 (`st:wave:background`), conventions, the fundamental
theorem, Bochner integration and products (a), (c). The interval formulas
retain one-sided derivatives and the Lebesgue endpoint convention.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Curvature.Wave

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {w g : ℝ → E}

/-- Endpoints do not affect the integral. The norm inequality uses the
total Bochner integral, including for nonintegrable inputs. -/
theorem interval_bounds (hab : a ≤ b) (w : ℝ → E) :
    (∫ t in a..b, w t) = (∫ t in Ioc a b, w t) ∧
    (∫ t in a..b, w t) = (∫ t in Icc a b, w t) ∧
    ‖∫ t in a..b, w t‖ ≤ (∫ t in a..b, ‖w t‖) ∧
    (ContinuousOn w (Icc a b) →
      IntervalIntegrable w volume a b ∧ IntervalIntegrable (fun t ↦ ‖w t‖) volume a b) :=
  ⟨intervalIntegral.integral_of_le hab,
    (intervalIntegral.integral_of_le hab).trans integral_Icc_eq_integral_Ioc.symm,
    intervalIntegral.norm_integral_le_integral_norm hab,
    fun hc ↦ ⟨hc.intervalIntegrable_of_Icc hab, hc.norm.intervalIntegrable_of_Icc hab⟩⟩

/-- Agreement on the closed interval suffices for within-derivatives at
both ends and for right derivatives before the right endpoint. -/
theorem extension_independence (he : EqOn w g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b)
    (v : E) :
    (HasDerivWithinAt w v (Icc a b) t ↔ HasDerivWithinAt g v (Icc a b) t) ∧
    (t < b → (HasDerivWithinAt w v (Ioi t) t ↔ HasDerivWithinAt g v (Ioi t) t)) := by
  refine ⟨⟨fun h ↦ h.congr (fun _ hx ↦ (he hx).symm) (he ht).symm,
    fun h ↦ h.congr (fun _ hx ↦ he hx) (he ht)⟩, fun htb ↦ ?_⟩
  have he' : w =ᶠ[𝓝[>] t] g := by
    filter_upwards [Ioc_mem_nhdsGT htb] with s hs
    exact he ⟨ht.1.trans hs.1.le, hs.2⟩
  exact ⟨fun h ↦ h.congr_of_eventuallyEq he'.symm (he ht).symm,
    fun h ↦ h.congr_of_eventuallyEq he' (he ht)⟩

/-- Leibniz on a positive-length closed time interval, for the underlying
real bilinear map, including a complex bilinear map or Hermitian pairing. -/
theorem time_product {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → E} {u : ℝ → F} {k : ℕ∞} (hab : a < b) (P : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {C : ℝ} (hP : ∀ x y, ‖P x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hf : ContDiffOn ℝ k f (Icc a b)) (hu : ContDiffOn ℝ k u (Icc a b)) :
    ContDiffOn ℝ k (fun t ↦ P (f t) (u t)) (Icc a b) ∧
    ∀ n : ℕ, (n : ℕ∞) ≤ k → ∀ t ∈ Icc a b,
      iteratedDerivWithin n (fun s ↦ P (f s) (u s)) (Icc a b) t =
        ∑ i ∈ Finset.range (n + 1), n.choose i •
          P (iteratedDerivWithin i f (Icc a b) t) (iteratedDerivWithin (n - i) u (Icc a b) t) :=
  Time.leibniz ordConnected_Icc
    ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩ P C hP hf hu

variable [CompleteSpace E]

/-- Right derivatives only on the open interval suffice. -/
theorem right_fundamental (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hg : IntegrableOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt w (g t) (Ioi t) t) :
    (∫ t in a..b, g t) = w b - w a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hw hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg)

/-- The primitive uses the original representative inside the integral.
The clamped extension supplies the derivative at both endpoints. -/
theorem continuous_primitive (hab : a < b) (hw : ContinuousOn w (Icc a b)) :
    ContDiffOn ℝ 1 (fun t ↦ ∫ r in a..t, w r) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ ∫ r in a..s, w r) (w t) (Icc a b) t := by
  let W : C(Icc a b, E) := ⟨(Icc a b).restrict w, continuousOn_iff_continuous_restrict.mp hw⟩
  let q : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let A := CurveIntegral.primitive hab.le q W
  have he (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ r in a..s, w r) = CurveIntegral.extend hab.le A s := by
    rw [show CurveIntegral.extend hab.le A s = A ⟨s, hs⟩ from
      CurveIntegral.extend_coe hab.le A ⟨s, hs⟩]
    change _ = ∫ r in a..s, CurveIntegral.extend hab.le W r
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro r hr
    exact (CurveIntegral.extend_coe hab.le W ⟨r, hr.1, hr.2.trans hs.2⟩).symm
  have hd (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s ↦ ∫ r in a..s, w r) (w t) (Icc a b) t :=
    (CurveIntegral.primitive_hasDerivWithinAt hab.le q W ⟨t, ht⟩).congr he (he _ ht)
  have hU := uniqueDiffOn_Icc hab
  exact ⟨(contDiffOn_one_iff_derivWithin hU).mpr
    ⟨fun t ht ↦ (hd _ ht).differentiableWithinAt,
      hw.congr (fun t ht ↦ (hd t ht).derivWithin (hU t ht))⟩, hd⟩

theorem curve_increment (hab : a < b) (hw : ContDiffOn ℝ 1 w (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    w t = w a + ∫ s in a..t, derivWithin w (Icc a b) s := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hcont := (hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).mono hsub
  have hd (s) (hs : s ∈ Ioo a t) :
      HasDerivAt w (derivWithin w (Icc a b) s) s :=
    ((hw.differentiableOn one_ne_zero s (hsub (Ioo_subset_Icc_self hs))).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hw.continuousOn.mono hsub) hd (hcont.intervalIntegrable_of_Icc ht.1), add_sub_cancel]

theorem interval_linear [CompleteSpace F] (L : E →L[ℝ] F) (hw : IntervalIntegrable w volume a b) :
    L (∫ t in a..b, w t) = (∫ t in a..b, L (w t)) ∧
    (∫ t in a..a, w t) = 0 ∧ w a - w a = 0 :=
  ⟨(L.intervalIntegral_comp_comm hw).symm, intervalIntegral.integral_same, sub_self _⟩

end Curvature.Wave
