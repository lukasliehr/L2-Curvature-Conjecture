import Curvature.Sharp.Sobolev.Action
import Curvature.Sharp.Sobolev.FirstOrder

/-!
# A continuous injective map of the negative order classes

The action identity determines the sign and proves linearity on
the actual a.e. quotient. In particular it distinguishes different
input classes even at negative order.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ContDiff ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


theorem one_le_q (hs : s ∈ Ioo (0:ℝ) 1) : 1 ≤ ENNReal.ofReal (q s) :=
  ENNReal.one_le_ofReal.mpr (one_lt_q hs).le

abbrev DualInput (s : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E (ENNReal.ofReal (q s)) (volume : Measure X)

variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem negative_injective (hs : s ∈ Ioo (0:ℝ) 1) {h k : X → E}
    (hh : MemLp h (ENNReal.ofReal (q s))) (hk : MemLp k (ENNReal.ofReal (q s)))
    (he : negative hs hh = negative hs hk) : h =ᵐ[volume] k := by
  apply ae_eq_of_integral_contDiff_smul_eq (hh.locallyIntegrable (one_le_q hs))
    (hk.locallyIntegrable (one_le_q hs))
  intro φ hd hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  have hu := negative_action hs hh (hc'.toSchwartzMap hd')
  rw [he,negative_action hs hk] at hu
  simpa using hu.symm

section
variable [Fact (1 ≤ ENNReal.ofReal (q s))]

def inclusionLinear (hs : s ∈ Ioo (0:ℝ) 1) : DualInput s E →ₗ[ℂ] H (-s) E where
  toFun h := negative hs (Lp.memLp h)
  map_add' u v := by
    apply action_ext
    intro φ
    rw [negative_action,map_add]
    change _ = Hs.action (-s) (negative hs (Lp.memLp u)) φ +
      Hs.action (-s) (negative hs (Lp.memLp v)) φ
    rw [negative_action,negative_action,
      ← integral_add (test_integrable hs (Lp.memLp u) φ) (test_integrable hs (Lp.memLp v) φ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with x hx
    rw [hx,Pi.add_apply,smul_add]
  map_smul' c u := by
    apply action_ext
    intro φ
    rw [negative_action,RingHom.id_apply,map_smul]
    change _ = c • Hs.action (-s) (negative hs (Lp.memLp u)) φ
    rw [negative_action,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx,Pi.smul_apply,smul_comm]

def inclusion (hs : s ∈ Ioo (0:ℝ) 1) : DualInput s E →L[ℂ] H (-s) E :=
  (inclusionLinear hs).mkContinuous (C s) fun h => by
    rw [Lp.norm_def]
    exact negative_norm hs (Lp.memLp h)

theorem inclusion_injective (hs : s ∈ Ioo (0:ℝ) 1) :
    Function.Injective (inclusion (E := E) hs) :=
  fun h k he => Lp.ext (negative_injective hs (Lp.memLp h) (Lp.memLp k) he)

theorem inclusion_bound (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖inclusion (E := E) hs‖ ≤ C s :=
  (inclusion (E := E) hs).opNorm_le_bound (C_pos hs).le fun h => by
    rw [Lp.norm_def]
    exact negative_norm hs (Lp.memLp h)

theorem inclusion_action (hs : s ∈ Ioo (0:ℝ) 1) (h : DualInput s E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-s) (inclusion hs h) φ = ∫ x, φ x • h x :=
  negative_action hs (Lp.memLp h) φ

end

theorem dual_four {h : X → E} (hh : MemLp h (4/3)) :
    ∃ u : H (-(1/2)) E, (∀ φ : 𝓢(X,ℂ), Hs.action _ u φ = ∫ x, φ x • h x) ∧
      ‖u‖ ≤ C (1/2) * (eLpNorm h (4/3) volume).toReal ∧
      ∃ v : H (-1) E, ‖v‖ ≤ ‖u‖ ∧ Hs.action _ v = Hs.action _ u := by
  have he : ENNReal.ofReal (q (1/2)) = 4/3 := by
    rw [dual_four_exponent,ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hm : MemLp h (ENNReal.ofReal (q (1/2))) := he.symm ▸ hh
  let u := negative half_range hm
  have hn := negative_norm half_range hm
  have ha : (-1:ℝ) ≤ -(1/2) := by norm_num
  refine ⟨u,negative_action half_range hm,?_,Hs.lower ha u,Hs.norm_lower_le ha u,
    Hs.action_lower ha u⟩
  rw [← he]
  exact hn

end Curvature.Sharp.PlaneSobolev
