import Curvature.Exterior.WaveJets.Contractions

/-!
# Weighted product estimate for the wave expression

For `st:fd094-2:wave-jets`, give a single bound depending on the order,
the jet bound for the inverse metric, and the common coefficient
constant. The connection and trace carry the derivative scaling. The
second form already comes with the inverse scale in its own bound.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.WaveJets

open Angular (Space)
open Einstein (Mat)
open RoundJets (W)
open Optical.JetProducts (jet)

set_option synthInstance.maxSize 3072

def action : Chart.Lin (Mat 3) (Chart.Lin Space Space) := Optical.PositiveMaps.operator

def bound (m : ℕ) (T L : ℝ) :=
  2^m * L * ((‖trace‖ * L + 2^m * (2^m * ‖connection‖ * T * L) * L) +
    2^m * (2^m * ‖action‖ * L * L) * L)

theorem bound_nonneg {T L : ℝ} (m : ℕ) (ht : 0 ≤ T) (hl : 0 ≤ L) :
    0 ≤ bound m T L := by
  unfold bound
  positivity

theorem expression_le {R ε L T : ℝ} {w : W} {m : ℕ}
    {r : W → ℝ} {n : W → Space} {A K : W → Mat 3}
    {H : W → MetricDerivative} {D : W → W →L[ℝ] Space}
    (hr : 0 < R)
    (sr : ContDiffAt ℝ ∞ r w) (sn : ContDiffAt ℝ ∞ n w)
    (sa : ContDiffAt ℝ ∞ A w) (sk : ContDiffAt ℝ ∞ K w)
    (sh : ContDiffAt ℝ ∞ H w) (sd : ContDiffAt ℝ ∞ D w)
    (jr : jet m r w ≤ L) (jn : jet m n w ≤ L) (ja : jet m A w ≤ T)
    (jk : jet m K w ≤ L*ε/R) (jh : jet m H w ≤ L*ε) (jd : jet m D w ≤ L*ε) :
    jet m (expression R r n A H D K) w ≤ bound m T L * ε / R := by
  let f := trace ∘ D
  let g := fun y => ⟪connection (A y) (H y),n y⟫
  let k := fun y => ⟪action (K y) (n y),n y⟫
  have hf : ContDiffAt ℝ ∞ f w := trace.contDiff.contDiffAt.comp w sd
  have hg : ContDiffAt ℝ ∞ g w :=
    ((connection.contDiff.contDiffAt.comp w sa).clm_apply sh).inner ℝ sn
  have hk : ContDiffAt ℝ ∞ k w := ((action.contDiff.contDiffAt.comp w sk).clm_apply sn).inner ℝ sn
  have hd := (Optical.JetProducts.add hf hg m).trans
    (add_le_add (linear trace sd jd) (trilinear connection sa sh sn ja jh jn))
  have hs : ContDiffAt ℝ ∞ (fun y => R⁻¹ * (f + g) y) w :=
    contDiffAt_const.mul (hf.add hg)
  have he := (Optical.JetProducts.add hs hk m).trans
    (add_le_add (scale hr (hf.add hg) hd) (trilinear action sk sn sn jk jn jn))
  exact (negative_product sr (hs.add hk) jr he).trans_eq (by unfold bound; ring)

end Curvature.Exterior.WaveJets
