import Curvature.Exterior.Phase.Fields.Wave
import Curvature.Exterior.Phase.Scaling
import Curvature.Exterior.PhaseValue.Phase
import Curvature.Exterior.WaveJets.Scaling

/-!
# Physical fields in an angular chart

For Step 3 of `st:a16-exterior:phase`, express each scaled physical
field as the actual function of position and angle used in the chart
estimates. The momentum agrees at every angle by the spatial scaling
identity, with no change of the chart parameter.
-/

open Filter Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Sphere Space)
open RoundJets (W Index omega pullback)

variable {Λ R R₀ S s : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem pullback_rho (_hs : s ∈ d.J) (c : Index) :
    pullback c (scaled R (rho d (R*s))) = PhaseValue.ρ d c (R*s) := rfl

theorem pullback_lapse (hs : s ∈ d.J) (c : Index) :
    pullback c (scaled R (lapse d (R*s))) = fun w => Normalized.b d c s w - 1 :=
  funext fun w => congrArg (· - 1) (WaveJets.b_eq hs c w).symm

theorem pullback_momentum (hs : s ∈ d.J) (c : Index) :
    pullback c (scaled R (momentum d (R*s))) = Momentum.defect d c s :=
  funext fun w => congrArg (· - (omega c w.snd).val) (d.p_eq hs w.fst (omega c w.snd)).symm

theorem pullback_normal (hs : s ∈ d.J) (c : Index) :
    pullback c (scaled R (normal d (R*s))) =
      Normalized.N d c s - Normalized.NStar d c s :=
  funext fun w => congrArg (· - Normalized.NStar d c s w) (WaveJets.normal_eq hs c w).symm

theorem pullback_wave (_hs : s ∈ d.J) (c : Index) :
    pullback c (scaled R (wave d (R*s))) = WaveJets.wave d c s := rfl

end Curvature.Exterior.Phase
