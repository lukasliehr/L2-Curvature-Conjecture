import Curvature.Exterior.Interior.Cutoff.Trace
import Curvature.Exterior.Interior.Interpolation.Weighted

/-!
# Lᵖ estimates for the localized equation

For `st:fd094-1:schauder-step` take real norms after proving
finiteness of the weighted jets. The compact test and its Hessian
are measured on the same ball as the forcing and the drift.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Interior.Cutoff

open Einstein (Mat)
open Elliptic
open Extension.Ball.Density (D₁ D₂ D₂_continuous D₂_compact)

variable {r s p a b ε H : ℝ} {u : Space → ℝ} {A : Space → Mat 3} {B : Space → Space}

private def Bound (s p : ℝ) (v : Space → ℝ) (a : ℝ) :=
  MemLp v (ENNReal.ofReal p) (μ s) ∧ U s p v ≤ a

namespace Bound

variable {f g : Space → ℝ} {E : Type} [NormedAddCommGroup E] {v : Space → E}

private theorem add (hp : 1 ≤ ENNReal.ofReal p) (hf : Bound s p f a) (hg : Bound s p g b) :
    Bound s p (fun x => f x + g x) (a + b) := by
  refine ⟨hf.1.add hg.1,le_trans ?_ (add_le_add hf.2 hg.2)⟩
  unfold U
  rw [← ENNReal.toReal_add hf.1.2.ne hg.1.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.1.2.ne,hg.1.2.ne⟩)
    (eLpNorm_add_le hf.1.1 hg.1.1 hp)

private theorem of_norm (hv : MemLp v (ENNReal.ofReal p) (μ s)) :
    Bound s p (fun x => ‖v x‖) (eLpNorm v (ENNReal.ofReal p) (μ s)).toReal :=
  ⟨hv.norm,by rw [U,eLpNorm_norm]⟩

private theorem scale (ha : 0 ≤ a) (hv : MemLp v (ENNReal.ofReal p) (μ s)) :
    Bound s p (fun x => a * ‖v x‖) (a * (eLpNorm v (ENNReal.ofReal p) (μ s)).toReal) := by
  refine ⟨hv.norm.const_mul _,?_⟩
  change (eLpNorm (a • (fun x => ‖v x‖)) (ENNReal.ofReal p) (μ s)).toReal ≤ _
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg ha,eLpNorm_norm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]

private theorem dominates (hf : Bound s p f a) (h : ∀ x ∈ O s, ‖v x‖ ≤ f x) :
    (eLpNorm v (ENNReal.ofReal p) (μ s)).toReal ≤ a := by
  refine le_trans (ENNReal.toReal_mono hf.1.2.ne (eLpNorm_mono_ae_real ?_)) hf.2
  exact (ae_restrict_mem (show MeasurableSet (O s) from measurableSet_ball)).mono h

end Bound

theorem remainder_norm (hr : 0 < r) (hrs : r < s) (hp : 1 ≤ ENNReal.ofReal p)
    (hu : ContDiffOn ℝ ∞ u (O s)) (hm : MemLp u (ENNReal.ofReal p) (μ s)) :
    (eLpNorm (remainder r s u) (ENNReal.ofReal p) (μ s)).toReal ≤
      firstCost r s * Y r s p u + secondCost r s * U s p u := by
  have hg := (weighted_mem hr hrs hu (ENNReal.ofReal p)).1
  exact ((Bound.scale (costs hrs).1 hg).add hp (Bound.scale (costs hrs).2 hm)).dominates
    (fun _ hx => remainder_point hr hrs hu hx)

theorem trace_norm (hr : 0 < r) (hrs : r < s) (hp : 1 ≤ ENNReal.ofReal p)
    (hε : 0 ≤ ε) (hH : 0 ≤ H) (hu : ContDiffOn ℝ ∞ u (O s))
    (ha : ∀ x ∈ O s, ‖A x - 1‖ ≤ ε) (hb : ∀ x ∈ O s, ‖B x‖ ≤ H)
    (hj : MemLp (J A B u) (ENNReal.ofReal p) (μ s))
    (he : MemLp (remainder r s u) (ENNReal.ofReal p) (μ s)) :
    U s p (tr ∘ D₂ (test r s u)) ≤ U s p (J A B u) + ε * X r s p u + H * Y r s p u +
      √3 * (eLpNorm (remainder r s u) (ENNReal.ofReal p) (μ s)).toReal := by
  obtain ⟨hg,hh⟩ := weighted_mem hr hrs hu (ENNReal.ofReal p)
  have hχ : ∀ x, χ r s x ∈ Icc (0:ℝ) 1 :=
    (radial_cutoff (Or.inr rfl) (0:Space) hr hrs).2.2.2.1
  have h₁ := (Bound.of_norm hj).add hp (Bound.scale hε hh)
  have h₂ := (h₁.add hp (Bound.scale hH hg)).add hp (Bound.scale (Real.sqrt_nonneg 3) he)
  exact h₂.dominates (v := tr ∘ D₂ (test r s u)) fun x hx =>
    trace_point (hχ x) (ha _ hx) (hb _ hx) u

theorem estimate (hr : 0 < r) (hrs : r < s) (hp : 1 < p) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hu : ContDiffOn ℝ ∞ u (O s))
    (ha : ∀ x ∈ O s, ‖A x - 1‖ ≤ ε) (hb : ∀ x ∈ O s, ‖B x‖ ≤ H)
    (hm : MemLp u (ENNReal.ofReal p) (μ s)) (hj : MemLp (J A B u) (ENNReal.ofReal p) (μ s)) :
    X r s p u ≤ CZ.C p * (U s p (J A B u) + ε * X r s p u + H * Y r s p u) +
      (1 + √3 * CZ.C p) * (firstCost r s * Y r s p u + secondCost r s * U s p u) := by
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hc := zero_le_one.trans (CZ.one_le_C p)
  obtain ⟨hv,hk,ht⟩ := test_properties hr hrs hu
  have hD : MemLp (D₂ (test r s u)) (ENNReal.ofReal p) (μ s) :=
    ((D₂_continuous hv).memLp_of_hasCompactSupport (μ := volume)
      (D₂_compact hk)).mono_measure Measure.restrict_le_self
  have he : MemLp (remainder r s u) (ENNReal.ofReal p) (μ s) :=
    hD.sub (weighted_mem hr hrs hu _).2
  have hX : X r s p u ≤ (eLpNorm (D₂ (test r s u)) (ENNReal.ofReal p) (μ s)).toReal +
      (eLpNorm (remainder r s u) (ENNReal.ofReal p) (μ s)).toReal := by
    refine ((Bound.of_norm hD).add hp' (Bound.of_norm he)).dominates (v := principal r s u)
      (fun x _ => ?_)
    rw [remainder,Pi.sub_apply]
    exact norm_le_norm_add_norm_sub _ _
  refine hX.trans ((add_le_add (real_test hp hv hk ht) le_rfl).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (trace_norm hr hrs hp' hε hH hu ha hb hj he) hc) le_rfl).trans ?_
  have hR := mul_le_mul_of_nonneg_left (remainder_norm hr hrs hp' hu hm)
    (by positivity : 0 ≤ 1 + √3 * CZ.C p)
  linarith only [hR]

end Curvature.Exterior.Interior.Cutoff
