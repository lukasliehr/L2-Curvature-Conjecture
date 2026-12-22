import Curvature.Exterior.Interior.Cutoff
import Curvature.Exterior.Interior.Interpolation
import Curvature.Exterior.Interior.Morrey

/-!
# Interior estimate with bounded drift

Lemma 70.10 (`st:fd094-1:schauder-step`). The elliptic estimate
needs no control of any derivative of the coefficients. Localized
derivatives are integrable before the first-order term is absorbed.
Only then do we restrict them to the smaller ball and use Morrey.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Interior

open Einstein (Mat)
open Extension.Ball.Density (D₁ D₂)
open Extension.Classical (holderNorm)

variable {r s p H : ℝ} {u : Space → ℝ}

theorem restrict_norm {E : Type*} [NormedAddCommGroup E] {v w : Space → E}
    (hrs : r < s) (hv : MemLp v (ENNReal.ofReal p) (μ s)) (he : EqOn v w (O r)) :
    MemLp w (ENNReal.ofReal p) (μ r) ∧
      (eLpNorm w (ENNReal.ofReal p) (μ r)).toReal ≤
        (eLpNorm v (ENNReal.ofReal p) (μ s)).toReal := by
  have hm : μ r ≤ μ s := Measure.restrict_mono_set _ (ball_subset_ball hrs.le)
  have he' : v =ᵐ[μ r] w := (ae_restrict_mem measurableSet_ball).mono fun _ hx => he hx
  refine ⟨(hv.mono_measure hm).ae_eq he',ENNReal.toReal_mono hv.2.ne ?_⟩
  rw [← eLpNorm_congr_ae he']
  exact eLpNorm_mono_measure _ hm

theorem plateau (hr : 0 < r) (hrs : r < s) (hu : ContDiffOn ℝ ∞ u (O s)) (p : ℝ) :
    MemLp (D₁ u) (ENNReal.ofReal p) (μ r) ∧ MemLp (D₂ u) (ENNReal.ofReal p) (μ r) ∧
    (eLpNorm (D₂ u) (ENNReal.ofReal p) (μ r)).toReal +
      (eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r)).toReal ≤ X r s p u + Y r s p u := by
  have hi : EqOn (χ r s) (fun _ => 1) (O r) :=
    (radial_cutoff (Or.inr rfl) 0 hr hrs).2.2.2.2.1
  obtain ⟨h₁,h₂⟩ := weighted_mem hr hrs hu (ENNReal.ofReal p)
  have hh := restrict_norm (w := D₂ u) hrs h₂ (fun _ hx => by simp only [hi hx,one_pow,one_smul])
  have hg := restrict_norm (w := D₁ u) hrs h₁ (fun _ hx => by simp only [hi hx,one_smul])
  exact ⟨hg.1,hh.1,add_le_add hh.2 hg.2⟩

/-- All three norms are genuine extended norms on the open smaller
ball. The right side has a real value by the two input memberships. -/
theorem estimate (hr : 0 < r) (hrs : r < s) (hp : p = 6 ∨ p = 12) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Space → Mat 3) (B : Space → Space) (u : Space → ℝ),
      ContDiffOn ℝ ∞ u (O s) →
      (∀ x ∈ O s, ‖A x - 1‖ ≤ Elliptic.CZ.Localization.ε p (1/2) 2) →
      (∀ x ∈ O s, ‖B x‖ ≤ H) →
      MemLp u (ENNReal.ofReal p) (μ s) → MemLp (J A B u) (ENNReal.ofReal p) (μ s) →
      eLpNorm (D₂ u) (ENNReal.ofReal p) (μ r) + eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r) +
        holderNorm (O r) 1 (1-3/p) u ≤ ENNReal.ofReal (C * W s p A B u) := by
  obtain ⟨K,hK,h⟩ := cutoff_bound hr hrs hp hH
  have hp' : 2 < p := by rcases hp with rfl | rfl <;> norm_num
  let D := absorbConstant r s p K
  let M := morreyConstant r p
  have hd : 0 < D := absorbConstant_pos hrs hp' hK.le
  have hm : 0 < M := morreyConstant_pos hr hp
  refine ⟨D + M * (1+D),by positivity,?_⟩
  intro A B u hu hA hB h₀ hj
  have hw : U s p u ≤ W s p A B u := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hxy := absorption hr hrs hp' hu h₀ hK.le hw (h A B u hu hA hB h₀ hj)
  obtain ⟨h₁,h₂,hder⟩ := plateau hr hrs hu p
  have hsum := hder.trans hxy
  have hv := restrict_norm hrs h₀ (eqOn_refl u (O r))
  have hmor := morrey_bound hr hp (hu.mono (ball_subset_ball hrs.le)) hv.1 h₁ h₂
  have hw' : 0 ≤ W s p A B u := ENNReal.toReal_nonneg.trans hw
  rw [add_mul _ (M * _),ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (hmor.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine le_trans (b := ENNReal.ofReal ((eLpNorm (D₂ u) (ENNReal.ofReal p) (μ r)).toReal +
      (eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r)).toReal)) ?_ (ENNReal.ofReal_le_ofReal hsum)
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h₂.2.ne,ENNReal.ofReal_toReal h₁.2.ne]
  · rw [mul_assoc M,add_mul,one_mul,add_assoc,add_comm
      (eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r)).toReal]
    exact mul_le_mul_of_nonneg_left (add_le_add (hv.2.trans hw) hsum) hm.le

end Curvature.Exterior.Interior
