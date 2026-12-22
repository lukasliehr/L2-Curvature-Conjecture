import Curvature.Initial.CompactPair.Twice

/-!
# Cancellation on the two sides of the physical ball

Inside the ball the cutoff is locally constant. Outside, the two
cut amplitudes agree locally, including their derivatives. This
removes all terms with derivatives of the cutoff.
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

def B (q : Frequencies) (x : Ambient) := amplitude P x (unit q.1) (unit q.2)
def B₀ (q : Frequencies) (_ : Ambient) := background P (unit q.1) (unit q.2)

theorem B_smooth (q : Frequencies) : ContDiff ℝ 2 (B P q) :=
  (P.b.value_spatial (unit q.1)).mul
    (Complex.conjCLE.contDiff.comp (P.c.value_spatial (unit q.2)))

theorem flat_osc (q : Frequencies) {x : Ambient} (hx : P.G.R₀ ≤ ‖x‖) :
    oscillation P.G.u q x = oscillation flat q x := by
  simp only [oscillation,wave,P.G.affine _ x hx,flat]

theorem cancel (q : Frequencies) (x : Ambient) :
    (P.G.metric.J x:ℂ) * after P P.G q (B P q) x - after P euclidean q (B₀ P q) x =
      (P.G.metric.J x:ℂ) * (oscillation P.G.u q x * adjoint P x (unit q.1) (unit q.2)) := by
  let w := unit q.1
  let z := unit q.2
  by_cases hx : ‖x‖ ≤ P.G.R₀
  · have he (V : Ambient → ℂ) : (fun y => cut P y * V y) =ᶠ[𝓝 x] V :=
      (cut_one P hx).mono fun _ hy => by dsimp only; rw [hy,one_mul]
    have ha := action_local P.G w z (he (B P q))
    have hb := action_local euclidean w z (he (B₀ P q))
    rw [after,after,ha,hb,show action euclidean w z (B₀ P q) x = 0 from
      flat_zero_action w z _ x,mul_zero,sub_zero]
    rfl
  have hn := not_le.mp hx
  have he := exterior_action P w z (cut P) (show x ∈ {y | P.G.R₀ < ‖y‖} from hn)
  change action P.G w z (fun y => cut P y * B P q y) x =
    action euclidean w z (fun y => cut P y * B₀ P q y) x at he
  rw [density_flat P hn.le,Complex.ofReal_one,one_mul,one_mul,adjoint_zero P _ _ hn,
    after,after,flat_osc P q hn.le,he]
  rw [mul_zero]
  exact sub_eq_zero.mpr rfl

theorem spatial_identity {q : Frequencies} (hq : q ∈ spectral P) :
    physicalTerm P q - flatTerm P q =
      1 / radii q * (∫ x, oscillation P.G.u q x * adjoint P x (unit q.1) (unit q.2)
        ∂P.G.volumeG) := by
  have hr := norm_pos_iff.mpr (P.pair.left.ne_zero hq.1)
  have hs := norm_pos_iff.mpr (P.pair.right.ne_zero hq.2)
  obtain ⟨ha,hi⟩ := twice P P.G q hr hs (P.pair_U hq.1.2 hq.2.2 hr hs) (B P q) (B_smooth P q)
  obtain ⟨hb,hj⟩ := twice P euclidean q hr hs (flat_open P hq.1.2 hq.2.2 hr hs)
    (B₀ P q) (contDiff_const (c := background P (unit q.1) (unit q.2)))
  rw [euclidean_volume] at hb hj
  change physicalTerm P q = _ at ha
  change flatTerm P q = _ at hb
  rw [ha,hb,← mul_sub]
  apply congrArg ((1 / radii q) * ·)
  rw [(density P.G _).2,(density P.G _).2,← integral_sub ((density P.G _).1.mp hi) hj]
  exact integral_congr_ae (.of_forall (cancel P q))

end Curvature.Initial.CompactPair
