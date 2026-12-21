import Curvature.Harmonic.Finish.Correction
import Curvature.Harmonic.Finish.Coefficient
import Curvature.Harmonic.Finish.Product

/-!
# Absorbing the correction and identifying the harmonic flux

For `st:fd019-3:finish-chart`, the constants are chosen before the
metric and all three coordinate columns. The product estimate is
applied only after qualitative finiteness of the gradient norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat part flux)

theorem absorb_product {d a b : ℝ≥0∞} (hd : d < ⊤) (hb : b < ⊤)
    (ha : a ≤ ENNReal.ofReal (1/2)) (h : d ≤ b + a*d) : d ≤ 2*b := by
  have hh := h.trans (add_le_add le_rfl (mul_le_mul_left ha _))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hb.ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.ne⟩) hh
  rw [ENNReal.toReal_add hb.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.ne),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at hr
  rw [← ENNReal.toReal_le_toReal hd.ne (ENNReal.mul_ne_top (by norm_num) hb.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith

/-- All three smooth equations use the density of the same matrix G. -/
def HarmonicOnThree (G : X → Mat 3) (Y : X → X) : Prop :=
  ∀ i : Fin 3, ∀ y ∈ ball (0 : X) 3, (∑ a, part a (fun z =>
    ∑ b, flux G a b z * part b (fun t => Y t i) z) y) = 0

def Column (q : X → Mat 3) (i : Fin 3) (u : X → ℝ) : Prop :=
  ∀ x, (∑ a, part a (fun y =>
    (euclideanOperator (q y) (Sobolev.axis i + D₁ u y)) a) x) = 0

theorem harmonic_flux {G q : X → Mat 3} {u : Fin 3 → X → ℝ}
    (he : EqOn q (densityMatrix ∘ G) (ball 0 (7/2)))
    (hs : ∀ i, ContDiff ℝ ∞ (u i)) (hh : ∀ i, Column q i (u i)) :
    HarmonicOnThree G (corrected u) := by
  intro i y hy
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (hh i y)
  have heq : (fun z => ∑ b, flux G a b z * part b (fun t => corrected u t i) z)
      =ᶠ[𝓝 y] fun z => (euclideanOperator (q z) (Sobolev.axis i + D₁ (u i) z)) a := by
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (3:ℝ) ≤ 7/2) hy)]
      with z hz
    rw [he hz, ← congrFun (corrected_gradient hs i) z, euclideanOperator_apply]
    rfl
  rw [part, part, heq.fderiv_eq]

/-- With C chosen independently of q, the energy inequality implies
the desired small bound on any smooth column. -/
theorem column_estimate : ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : X → Mat 3) (u : X → ℝ) (i : Fin 3),
    ContDiff ℝ ∞ P → HasCompactSupport P → ContDiff ℝ ∞ u → h2 univ (D₁ u) < ⊤ →
    h2 univ (D₁ u) ≤ h2 univ (fun x => euclideanOperator (P x) (Sobolev.axis i + D₁ u x)) →
    ENNReal.ofReal C * h2 univ P ≤ ENNReal.ofReal (1/2) →
    h2 univ (D₁ u) ≤ 2 * h2 univ P := by
  obtain ⟨C,hC,hp,_⟩ := product_constant
  refine ⟨C,hC,fun P u i hP hk hu hd he hs => ?_⟩
  exact absorb_product hd (h2_compact hP hk) hs
    (he.trans (hp P (D₁ u) i hP hk (Elliptic.classicalGradient_smooth hu) hd))

end Curvature.Harmonic.Finish
