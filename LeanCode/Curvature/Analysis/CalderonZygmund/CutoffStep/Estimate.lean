import Curvature.Analysis.CalderonZygmund.CutoffStep.Source
import Curvature.Analysis.CalderonZygmund.CutoffStep.Absorb

/-!
# Localized estimate in the original measure

After applying the mixed iteration on the ambient space, return
all three norms to the original open set. The symmetry assumption
on the variable coefficient is unnecessary here.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

open Weighted (Region vol gradient LocalSobolev)
open Sobolev (classicalGradient LocalSquare)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Region} {u : X → E} {χ : X → ℝ} (L : E →L[ℝ] ℂ)

variable {A : Mat 3 ℝ} {a : X → Mat 3 ℝ} {lam Λ p : ℝ}

theorem error_meas (ha : AEStronglyMeasurable a (vol O)) (A : Mat 3 ℝ) :
    AEStronglyMeasurable ((O : Set X).indicator (fun x => a x - A)) volume :=
  (aestronglyMeasurable_indicator_iff O.isOpen.measurableSet).mpr
    ((continuous_id.sub (continuous_const (y := A))).comp_aestronglyMeasurable ha)

theorem error_size {V : Type*} [NormedAddCommGroup V] {f : X → V} {ε : ℝ≥0∞}
    (hb : eLpNorm f ⊤ (vol O) ≤ ε) :
    eLpNorm ((O : Set X).indicator f) ⊤ volume ≤ ε :=
  (eLpNorm_indicator_eq_eLpNorm_restrict O.isOpen.measurableSet).trans_le hb

theorem estimate [CompleteSpace E] (hL : ∀ v, ‖L v‖ = ‖v‖)
    (hp : 2 ≤ p) (hA : Frozen.Data A lam Λ)
    (ha : AEStronglyMeasurable a (vol O))
    (hb : eLpNorm (fun x => a x - A) ⊤ (vol O) ≤ ENNReal.ofReal (Localization.ε p lam Λ))
    (hu : LocalSobolev O 2 u) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ O)
    (hf : MemLp (source O χ a u)
      (ENNReal.ofReal p) (vol O))
    (hd : MemLp (fun x => ‖classicalGradient χ x‖ * ‖gradient O u x‖)
      (ENNReal.ofReal p) (vol O)) :
    let M := ENNReal.ofReal (Localization.constant p lam Λ)
    eLpNorm (fun x => χ x • Weighted.hessian O u x) (ENNReal.ofReal p) (vol O) ≤
      2 * M * eLpNorm (source O χ a u)
        (ENNReal.ofReal p) (vol O) +
      42 * M * ENNReal.ofReal Λ *
        eLpNorm (fun x => ‖classicalGradient χ x‖ * ‖gradient O u x‖) (ENNReal.ofReal p) (vol O) := by
  have he := lower_mem L hu hχ hk ht
  have hE : MemLp (lower L O χ u) (ENNReal.ofReal p) volume :=
    ⟨he.1,(lower_size L hL u ht _).trans_lt hd.2⟩
  have hw := (absorb hA hp (error_meas ha A) (error_size hb) (localized_mem L hu hχ hk ht)
    (leading_mem L hu hχ hk ht) he (rows L hu hχ hk ht) (leading_symm L O χ u)
    (source_eq L a A u ht) (extended_mem L hf) hE).2
  rw [leading_size L hL u ht,lower_size L hL u ht,extended_size L hL] at hw
  exact hw

end Curvature.Elliptic.CZ.CutoffStep
