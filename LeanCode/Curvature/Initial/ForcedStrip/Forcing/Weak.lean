import Curvature.Initial.ForcedStrip.Forcing.Weak.Pairing

/-!
# Negative order products in the mixed norms

Lemma 49.16 (`st:initial-angular:r-forcing`). Take the products only
on the common set of times on which both horizontal classes exist.
The scalar estimate and the full contraction with g use the same
time comparison.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafH componentsH components mixedH mixedComponents timeLp timeMeasure)
open Phase (coordinate)
open LapseMultipliers (vector)
open RicciCoordinates (form)

set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {w : Sphere} {τ : Types} {CL ε : ℝ} {g k : Field}
    {f u v : ℝ → ℝ≥0∞} {A B C : ℝ≥0∞}

theorem finite_time_ae (h : timeLp 2 v < ⊤) : ∀ᵐ s ∂timeMeasure, v s < ⊤ := by
  rw [timeLp] at h
  split_ifs at h with hv
  · have he := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp h
    simp only [enorm_eq_self] at he
    filter_upwards [ae_lt_top' (hv.pow_const (2:ℝ≥0∞).toReal) he.ne] with s hs
    by_contra! h'
    exact hs.ne (ENNReal.rpow_eq_top_iff.mpr (.inr ⟨top_unique h',by norm_num⟩))
  exact (lt_irrefl _ h).elim

theorem time_ae_le (hf : AEMeasurable f timeMeasure) (hv : timeLp 2 v < ⊤)
    (he : ∀ᵐ s ∂timeMeasure, f s ≤ C * v s) : timeLp 2 f ≤ C * timeLp 2 v := by
  rw [timeLp] at hv
  rw [timeLp,if_pos hf,timeLp]
  split_ifs at hv ⊢ with hm
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm.aestronglyMeasurable
      (by simpa only [enorm_eq_self] using he)
  exact (lt_irrefl _ hv).elim

theorem product_time (hf : AEMeasurable f timeMeasure) (hA : A < ⊤)
    (hu : ∀ᵐ s ∂timeMeasure, u s ≤ A) (hv : timeLp 2 v < ⊤)
    (he : ∀ s ∈ times 2, u s < ⊤ → v s < ⊤ → f s ≤ C * u s * v s) :
    timeLp 2 f ≤ C * A * timeLp 2 v := by
  apply time_ae_le hf hv
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    hu,finite_time_ae hv] with s hs h₁ h₂
  exact (he s hs (h₁.trans_lt hA) h₂).trans (mul_le_mul_left (mul_le_mul_right h₁ _) _)

theorem scalar_product (H : Datum τ CL ε g k F) {a b : Ambient → ℝ}
    (ha : Regular (F.S w) a) (hb : Regular (F.S w) b) (hA : A < ⊤)
    (hu : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) a ≤ A)
    (hv : mixedH F w 2 (-1/2) b < ⊤) :
    mixedH F w 2 (-3/2) (a * b) ≤ ENNReal.ofReal CL * A * mixedH F w 2 (-1/2) b := by
  have hp : Regular (F.S w) (a*b) :=
    (VectorTrace.regular_prod ha hb).post (φ := fun z => z.1 * z.2)
      (contDiff_fst.mul contDiff_snd)
  exact product_time (Measurable.scalar_ae hp _) hA hu hv
    (fun _ hs => weak_scalar H hs ha hb)

theorem vector_product (H : Datum τ CL ε g k F) {a b : Ambient → Ambient}
    (ha : Regular (F.S w) a) (hb : Regular (F.S w) b) (hA : A < ⊤)
    (hu : ∀ᵐ s ∂timeMeasure, componentsH F w s (1/2) (coordinate a) ≤ A)
    (hv : mixedComponents F w 2 (-1/2) (coordinate b) < ⊤) :
    mixedH F w 2 (-3/2) (fun x => form (g x) (a x) (b x)) ≤
      ENNReal.ofReal CL * A * mixedComponents F w 2 (-1/2) (coordinate b) :=
  product_time (Measurable.scalar_ae
    ((((H.ambient.joint_form F).restrict w).apply ha).apply hb) _) hA hu hv
    (fun _ hs => weak_vector H hs ha hb)

end Curvature.Initial.ForcedStrip.Forcing
