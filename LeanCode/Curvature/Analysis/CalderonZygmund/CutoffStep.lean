import Curvature.Analysis.CalderonZygmund.CutoffStep.Estimate
import Curvature.Analysis.CalderonZygmund.CutoffStep.Local

/-!
# Freezing the divergence and curl of a localized gradient

Lemma `st:cz-b:cutoff-step`. Both scalar cases use the ordered weak
Hessian and the exact joint array norm. `local_iff` identifies the
local Sobolev hypothesis with the relatively compact open formulation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.CZ
open Weighted (Region vol LocalSobolev)
open Sobolev (classicalGradient)

variable {O : Region} {χ : X → ℝ}
variable {A : Mat 3 ℝ} {a : X → Mat 3 ℝ} {lam Λ p : ℝ}

theorem cutoff_real {u : X → ℝ}
    (hp : 2 ≤ p) (hA : Frozen.Data A lam Λ)
    (ha : AEStronglyMeasurable a (vol O))
    (hb : eLpNorm (fun x => a x - A) ⊤ (vol O) ≤ ENNReal.ofReal (Localization.ε p lam Λ))
    (hu : LocalSobolev O 2 u) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ O)
    (hf : MemLp (fun x => χ x * ∑ i, ∑ j, a x i j * Weighted.hessian O u x i j)
      (ENNReal.ofReal p) (vol O))
    (hd : MemLp (fun x => ‖classicalGradient χ x‖ * ‖Weighted.gradient O u x‖)
      (ENNReal.ofReal p) (vol O)) :
    let M := ENNReal.ofReal (Localization.constant p lam Λ)
    eLpNorm (fun x => χ x • Weighted.hessian O u x) (ENNReal.ofReal p) (vol O) ≤
      2 * M * eLpNorm (fun x => χ x * ∑ i, ∑ j, a x i j * Weighted.hessian O u x i j)
        (ENNReal.ofReal p) (vol O) +
      42 * M * ENNReal.ofReal Λ *
        eLpNorm (fun x => ‖classicalGradient χ x‖ * ‖Weighted.gradient O u x‖) (ENNReal.ofReal p) (vol O) :=
  CutoffStep.estimate Complex.ofRealCLM (fun x => Complex.norm_real x)
    hp hA ha hb hu hχ hk ht hf hd

theorem cutoff_complex {u : X → ℂ}
    (hp : 2 ≤ p) (hA : Frozen.Data A lam Λ)
    (ha : AEStronglyMeasurable a (vol O))
    (hb : eLpNorm (fun x => a x - A) ⊤ (vol O) ≤ ENNReal.ofReal (Localization.ε p lam Λ))
    (hu : LocalSobolev O 2 u) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ O)
    (hf : MemLp (fun x => χ x • ∑ i, ∑ j, a x i j • Weighted.hessian O u x i j)
      (ENNReal.ofReal p) (vol O))
    (hd : MemLp (fun x => ‖classicalGradient χ x‖ * ‖Weighted.gradient O u x‖)
      (ENNReal.ofReal p) (vol O)) :
    let M := ENNReal.ofReal (Localization.constant p lam Λ)
    eLpNorm (fun x => χ x • Weighted.hessian O u x) (ENNReal.ofReal p) (vol O) ≤
      2 * M * eLpNorm (fun x => χ x • ∑ i, ∑ j, a x i j • Weighted.hessian O u x i j)
        (ENNReal.ofReal p) (vol O) +
      42 * M * ENNReal.ofReal Λ *
        eLpNorm (fun x => ‖classicalGradient χ x‖ * ‖Weighted.gradient O u x‖) (ENNReal.ofReal p) (vol O) :=
  CutoffStep.estimate (ContinuousLinearMap.id ℝ ℂ) (fun _ => rfl)
    hp hA ha hb hu hχ hk ht hf hd

end Curvature.Elliptic.CZ
