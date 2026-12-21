import Curvature.Registration.Global.Volume.Small
import Curvature.Registration.Global.Volume.Large

/-!
# Volume radius on a registered window

Lemma 120.25 (`st:global-maximal:volume`). The small-ball test
uses the translated terminal harmonic chart at the chosen centre.
At the transition radius itself the large-ball inclusion already
suffices. No lower bound on the initial radius is used to divide.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Overlap
open Harmonic (X volumeMeasure)
open Extension.Classical (Choices Setup)
attribute [local instance] Temporal.Space.leaf_countable

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} {F : FamilyConstants} {A : SignedReference s cStar Cext M η}
    {ι : Type*} {I : ι → Base W F A} (h : Overlap I)
include h

theorem volume_interval {cΩ : ℝ} (hc : 0 < cΩ) (ht : W.b.val-W.a.val ≤ cΩ * W.r)
    (hs : 2*F.C₂*(W.b.val-W.a.val) ≤ W.r/4) :
    ENNReal.ofReal ((F.CV cΩ)⁻¹) * W.dev.radius W.a ≤ W.dev.radius W.b := by
  let u := (W.dev.radius W.a).toReal
  have hn : 0 ≤ u := ENNReal.toReal_nonneg
  have hV := F.CV_pos cΩ
  have he : ENNReal.ofReal ((F.CV cΩ)⁻¹) * W.dev.radius W.a = ENNReal.ofReal (u / F.CV cΩ) := by
    rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_pos.mpr hV).le,
      ENNReal.ofReal_toReal (W.dev.radius_upper W.a).2.1.ne]
  rw [he]
  apply (volumeRadius.le_iff _).mpr
  intro y ρ hρ
  rw [← ENNReal.ofReal_mul (by positivity)]
  rcases le_or_gt (2*F.C₂*(W.b.val-W.a.val)) ρ with hl|hl
  · exact h.large_ball hc ht y hρ hl
  obtain ⟨i,hi⟩ := h.covers y
  have hu : u / F.CV cΩ ≤ (4*π/3) / 8 :=
    (div_le_div_of_nonneg_left hn (by norm_num) (F.CV_eight hc)).trans
      (div_le_div_of_nonneg_right (W.dev.radius_upper W.a).2.2 (by norm_num))
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu (pow_nonneg hρ.1.le _))).trans
    ((I i).small_ball hi hρ.1 (hl.le.trans hs))

theorem volume {cΩ : ℝ} (hc : 0 < cΩ) (h₀ : W.a.val = 0)
    (ht : W.b.val ≤ cΩ * W.r) (hs : 2*F.C₂*W.b.val ≤ W.r/4) :
    ENNReal.ofReal ((F.CV cΩ)⁻¹) * volumeRadius W.D.metric 1 ≤ W.dev.radius W.b := by
  have he : W.b.val - W.a.val = W.b.val := by rw [h₀,sub_zero]
  have ha : W.a = ⟨0,W.J.zero⟩ := Subtype.ext h₀
  have H := h.volume_interval hc (he.trans_le ht) (by rwa [he])
  rwa [ha,W.dev.initial_radius] at H

end Curvature.Registration.Family.Overlap
