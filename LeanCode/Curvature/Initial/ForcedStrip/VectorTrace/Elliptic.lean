import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Recovery
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Second

/-!
# Pointwise tangential elliptic estimates on a closed graph

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Alongside
`planar_trace_le` and `tensorP_le`, recover the covariant Hessian of
the vector field from the same planar second partials. The estimates
hold at every time of the closed strip.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (length times)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {s : ℝ} {V : Ambient → Ambient}

include H in
theorem vectorPP_le (hV : Regular (F.S w) V) (hs : s ∈ times 2) (y : Plane) (R : Block) :
    let x := F.X w (s,y)
    let X := fun i => column F w s i y
    F.vectorPPLength g w V x ≤ 32 * ((∑ i, ∑ j, ‖R i j‖) +
      (∑ i, ∑ j, ‖R i j - F.vectorPP g w V x (X i) (X j)‖)) := by
  intro x X
  have hx : x ∈ F.S w := F.mem w ⟨hs,trivial⟩
  let e := F.leafFrame g w x
  obtain ⟨A,hA⟩ := vectorPP_bilinear H hV hx
  let b := total R + total (R - fun i j => A (X i) (X j))
  have hb : 0 ≤ b := add_nonneg (total_nonneg _) (total_nonneg _)
  simp only [Phase.vectorPPLength,← hA]
  change √(∑ i, ∑ j, length (g x) (A (e i) (e j)) ^ 2) ≤ 32 * b
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (8 * b) ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (block_bound H w hs y A R i j) 2
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      nlinarith only [sq_nonneg b]

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
