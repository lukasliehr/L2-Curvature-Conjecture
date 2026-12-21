import Curvature.Initial.RadialPlancherel.Line

/-!
# The half-line statement on its original domain

Lemma 30.16, `st:coarea:radial-plancherel` (i).
The input has no prescribed value at zero or at negative radii.
The positive subtype carries the restriction of Lebesgue measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.RadialPlancherel
open Atoms.FourierScale (kernel)
open Coarea.Polar (radial)

abbrev measure : Measure Positive := volume.comap Subtype.val

def transform (f : Positive → ℂ) (s : ℝ) :=
  ∫ r, kernel r.val s * f r ∂measure

theorem transform_eq {f : Positive → ℂ} (hf : Measurable f) :
    transform f = line (extend f) := by
  funext s
  rw [transform,line,radial,← integral_subtype_comap measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [(extension hf).2.1]

theorem half_line {f : Positive → ℂ} (hf : Measurable f)
    (hi : (∫⁻ r, ‖f r‖ₑ ∂measure) < ⊤)
    (hs : (∫⁻ r, ‖f r‖ₑ ^ 2 ∂measure) < ⊤) :
    Continuous (transform f) ∧ (∀ s, ‖transform f s‖ ≤ ∫ r, ‖f r‖ ∂measure) ∧
    (∫⁻ s, ‖transform f s‖ₑ ^ 2) = ENNReal.ofReal (2*π) * ∫⁻ r, ‖f r‖ₑ ^ 2 ∂measure := by
  have he (F : ℂ → ℝ≥0∞) :
      (∫⁻ r, F (extend f r) ∂radial) = ∫⁻ r, F (f r) ∂measure := by
    rw [radial,← lintegral_subtype_comap measurableSet_Ioi]
    exact lintegral_congr fun r => congrArg F ((extension hf).2.1 r)
  have he' : (∫ r, ‖extend f r‖ ∂radial) = ∫ r, ‖f r‖ ∂measure := by
    rw [radial,← integral_subtype_comap measurableSet_Ioi]
    exact integral_congr_ae (.of_forall fun r => congrArg norm ((extension hf).2.1 r))
  rw [transform_eq hf,← he',← he (fun z => ‖z‖ₑ^2)]
  exact (line_data (extension hf).1 ((he enorm).trans_lt hi) ((he (fun z => ‖z‖ₑ^2)).trans_lt hs)).2

end Curvature.Initial.RadialPlancherel
