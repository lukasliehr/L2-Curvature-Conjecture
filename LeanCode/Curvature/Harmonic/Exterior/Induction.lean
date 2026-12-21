import Curvature.Harmonic.Exterior.Induction.Highest
import Curvature.Harmonic.Exterior.Embedding

/-!
# One uniform exterior Sobolev induction step

Step 3 of `st:a3-harmonic-order:coordinates`. First fix the embedding
and multiplication constants from the lower-order bounds. The equations
then control every highest-order term for every compact cutoff. Passing
to the end by Fatou needs no initial top-order integrability there.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Calculus.ProductDerivative (Component Factor Field Word ordered)
open Weighted (exterior vol)
open Induction

variable {n : ℕ} {r D : ℝ} {L : List (List Factor)}

theorem induction_lower (hn : 2 ≤ n) (hr : 1 ≤ r) (hd : 0 < D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ G J : Field, ContDiffOn ℝ ∞ G (exterior r) →
      ContDiffOn ℝ ∞ J (exterior r) → Control G J (n-1) r D → Lower G J n r B := by
  obtain ⟨C,hC,he⟩ := embedding hn hr hd
  let B := max C D
  refine ⟨B,hC.trans (le_max_left _ _),fun G J hG hJ h => ?_⟩
  have hs (a : Factor) : ContDiffOn ℝ ∞ (a.value G J) (exterior (r+1)) :=
    (factor_smooth hG hJ a).mono (smaller (by linarith))
  have h₂ (a : Factor) (ha : a.degree ≤ n) :
      eLpNorm (a.value G J) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B := by
    unfold Factor.degree at ha
    exact (restrict_norm (by linarith : r ≤ r+1) _ _).trans
      ((h a.component a.word (by omega)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have h₆ (a : Factor) (ha : a.degree + 1 ≤ n) :
      eLpNorm (a.value G J) 6 (vol (exterior (r+1))) ≤ ENNReal.ofReal B := by
    unfold Factor.degree at ha
    exact ((he G J hG hJ h a.component a.word).1 (by omega)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  refine ⟨hC.trans (le_max_left _ _),hs,h₂,?_,h₆,?_⟩
  · intro a ha
    exact four_le ((hs a).continuousOn.aestronglyMeasurable (exterior _).isOpen.measurableSet)
      (h₂ a (by omega)) (h₆ a ha)
  · intro a ha
    unfold Factor.degree at ha
    exact ((he G J hG hJ h a.component a.word).2 (by omega)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))

theorem induction_step (hn : 2 ≤ n) (hr : 1 ≤ r) (hd : 0 < D)
    (hL : ∀ l ∈ L, (l.map Factor.degree).sum = n+1 ∧ 2 ≤ l.length) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G J : Field) (v : X → ℝ),
      ContDiffOn ℝ ∞ G (exterior r) → ContDiffOn ℝ ∞ J (exterior r) →
      (∀ x ∈ exterior r, ‖(G x)⁻¹ - 1‖ ≤ 1/2) →
      Control G J (n-1) r D → Equations G J n r D L v →
      MemLp v 2 (vol (exterior r)) → eLpNorm v 2 (vol (exterior r)) ≤ ENNReal.ofReal D →
      Control G J n (r+2) C := by
  obtain ⟨B,_,hb⟩ := induction_lower hn hr hd
  refine ⟨max D (topCost B D L),hd.trans_le (le_max_left _ _),?_⟩
  intro G J v hG hJ ha hl he hv hD c I hi
  rcases hi.eq_or_lt with hi|hi
  · have hh := hb G J hG hJ hl
    apply le_trans _ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    exact fatou (zero_lt_one.trans_le hr) (hh.smooth ⟨c,I⟩)
      fun _ hθ => highest_bound hh hθ hn hd.le hL ha he hv hD c I hi
  · exact (restrict_norm (by linarith : r ≤ r+2) _ _).trans ((hl c I (by omega)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end Curvature.Harmonic.ExteriorChart
