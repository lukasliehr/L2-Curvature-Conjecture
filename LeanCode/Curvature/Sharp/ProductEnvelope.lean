import Curvature.Sharp.ProductEnvelope.Real

/-!
# Three-frequency product envelope

Lemma `sc:sharp:product-envelope`. The bound on a pair of bands
uses `constant N = 2 * kernelConstant N ^ 3`. Both scalar fields use
`cost` for the two positive orders and for the Besov and L⁴ estimates.
The products are the almost-everywhere products in the original fields.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.ProductEnvelope

open Sobolev (L2Class Hs)

variable (C : Cutoff) {a b r : ℝ} {N l m : ℕ}

theorem integrable (v w : Plane) : Integrable (fun x => v x * w x) volume :=
  (L1.integrable_coeFn (multiply v w)).congr (multiply_ae v w)

theorem real_integrable (v w : RealPlane) : Integrable (fun x => v x * w x) volume :=
  (L1.integrable_coeFn (rmultiply v w)).congr (rmultiply_ae v w)

theorem real_localized {v w : RealPlane} (hN : 1 ≤ N) (hv : RealLocalized N l v)
    (hw : RealLocalized N m w) (k : ℕ) :
    ‖realBlock C k (realL1 ℝ (rmultiply v w))‖ₑ ≤
      ENNReal.ofReal (constant N) * envelopeKernel ((k:ℤ)-l) * envelopeKernel ((k:ℤ)-m) *
        (ENNReal.ofReal (scale l ^ (1/2:ℝ)) * ‖v‖ₑ) *
        (ENNReal.ofReal (scale m ^ (1/2:ℝ)) * ‖w‖ₑ) := by
  have h := localized C hN (complex_localized hv) (complex_localized hw) k
  rwa [← scalar_l1,block_scalar,complex_enorm,complex_enorm,complex_enorm] at h

include C in
theorem real_product (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v : RealH a) (w : RealH b) :
    ∃ z : RealH r, ⇑(Hs.realPhysical (output_nonneg ha hb hr) z) =ᵐ[volume]
        (fun x => Hs.realPhysical (nonneg ha) v x * Hs.realPhysical (nonneg hb) w x) ∧
      ‖z‖ ≤ cost * ‖v‖ * ‖w‖ := by
  have h := (size C ha hb hr (scalar v) (scalar w)).2
  rw [scalar_physical,scalar_physical,← scalar_l1,scalar_size,scalar_enorm,scalar_enorm] at h
  have ht := ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := cost))
    (enorm_lt_top (x := v))) (enorm_lt_top (x := w))
  obtain ⟨z,hz,he⟩ := real_realize (output_nonneg ha hb hr) _ (h.trans_lt ht)
  refine ⟨z,hz.trans (rmultiply_ae _ _),?_⟩
  have hn := ENNReal.toReal_mono ht.ne (he.trans_le h)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal cost_pos.le,toReal_enorm] using hn

theorem real_besov (v w : RealH (1/2)) :
    realSpatialBesov C (realL1 ℝ (rmultiply (Hs.realPhysical (nonneg half) v)
      (Hs.realPhysical (nonneg half) w))) ≤ ENNReal.ofReal cost * ‖v‖ₑ * ‖w‖ₑ := by
  have h := besov C (scalar v) (scalar w)
  rw [scalar_physical,scalar_physical,← scalar_l1,scalar_enorm,scalar_enorm,spatialBesov] at h
  rw [realSpatialBesov_eq]
  simpa only [block_scalar,complex_enorm] using h

include C in
theorem real_four (v : RealH (1/2)) :
    eLpNorm (Hs.realPhysical (nonneg half) v) 4 volume ≤ ENNReal.ofReal cost * ‖v‖ₑ := by
  have h := four C (scalar v)
  rw [scalar_physical,scalar_enorm,eLpNorm_congr_ae (complex_ae _)] at h
  refine le_trans (le_of_eq ?_) h
  exact eLpNorm_congr_norm_ae (.of_forall fun _ => (Complex.norm_real _).symm)

end Curvature.Sharp.ProductEnvelope
