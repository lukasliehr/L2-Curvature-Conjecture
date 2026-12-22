import Curvature.Initial.CompactPair.Locality
import Curvature.Initial.CompactPair.Reduction

/-!
# Adjoint calculation for fixed frequencies

The two phases have positive spatial frequency parameters. The
oscillation on the second side is conjugated before applying the
two ordered adjoints. This gives a positive reciprocal product.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

variable (G : Geometry) (q : Frequencies)
    (h₁ : 0 < ‖q.1‖) (h₂ : 0 < ‖q.2‖)

local notation "D" => G.pair (unit (Prod.fst q)) (unit (Prod.snd q)) ‖Prod.fst q‖ ‖Prod.snd q‖ h₁ h₂

theorem osc_eq : (D).osc = oscillation G.u q := by
  funext x
  change Complex.exp (Complex.I *
    ((‖q.1‖ * G.u (x,unit q.1) - ‖q.2‖ * G.u (x,unit q.2) : ℝ) : ℂ)) = _
  rw [oscillation,wave,wave,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul]
  congr 1
  ring

def after (G : Geometry) (q : Frequencies) (T : Ambient → ℂ) (x : Ambient) :=
  oscillation G.u q x * action G (unit q.1) (unit q.2) (fun y => cut P y * T y) x

theorem twice (hu : (D).U = univ) (T : Ambient → ℂ) (hT : ContDiff ℝ 2 T) :
    (∫ x, oscillation G.u q x * (cut P x * T x) ∂G.volumeG) =
      1 / radii q * (∫ x, after P G q T x ∂G.volumeG) ∧
    Integrable (after P G q T) G.volumeG := by
  let V := fun x => cut P x * T x
  have hc : ContDiffOn ℝ 2 V (D).U := ((cut_smooth P).mul hT).contDiffOn
  have hk : IsCompact (Double.support (D).U V) := by
    rw [hu,Double.support,univ_inter,univ_inter]
    exact (cut_compact P).mul_right
  have he := ((D).twice hc hk).2
  have hi := ((D).twice_integrable hc hk).2.2
  have ha (F : Ambient → ℂ) :
      (D).integrand F = fun x => oscillation G.u q x * F x := by
    rw [Double.Data.integrand,Double.extend,hu,indicator_univ,osc_eq]
    rfl
  rw [Double.Data.pairing,Double.Data.pairing,ha,ha] at he
  rw [ha] at hi
  exact ⟨he,hi⟩

end Curvature.Initial.CompactPair
