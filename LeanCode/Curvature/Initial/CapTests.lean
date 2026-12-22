import Curvature.Initial.CapTests.Hypotheses
import Curvature.Initial.CapTests.Pointwise
import Curvature.Initial.CapTests.Regularity

/-!
# Pointwise bounds in the diagonal cap estimates

Lemma `st:fd084-2:pointwise`. Apply the lifting principle to
every spatial essential supremum in (G2) and (S1). Only (G1),
(G2) and the qualitative and (S1) symbol hypotheses enter.
Neither synthesis bounds nor higher spatial regularity are needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space)
open CapTests (norm_le da_continuous dN_continuous)

namespace DiagonalCaps.Geometry.G2
variable {G : Geometry} {ε C₁ : ℝ} (h : G.G2 ε C₁)

include h

theorem lapse_bounds (w : Sphere) (x : Space) : G.a w x ∈ Icc (1/2:ℝ) (3/2) := by
  have hc : Continuous (G.a w) := continuousOn_univ.mp (G.phase w).a_regular.continuousOn
  have hv : eLpNorm (fun y => G.a w y - 1) ⊤ G.volumeG ≤ ENNReal.ofReal (1/2) := by
    simpa using h.lapse w
  have hb := norm_le G (by norm_num) (hc.sub continuous_const) hv x
  rw [Real.norm_eq_abs,abs_le,Pi.sub_apply] at hb
  exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

theorem da_bound (he : 0 ≤ ε) (hc : 0 ≤ C₁) (w : Sphere) (x : Space) :
    G.daLength w x ≤ C₁ * ε :=
  (le_abs_self _).trans (norm_le G (mul_nonneg hc he) (da_continuous G w) (h.angular_lapse w) x)

theorem dN_bound (hc : 0 ≤ C₁) (w : Sphere) (x : Space) : G.dNLength w x ≤ C₁ :=
  (le_abs_self _).trans (norm_le G hc (dN_continuous G w) (h.angular_normal w) x)

end DiagonalCaps.Geometry.G2

namespace StructuredSymbol.Pair
variable (P : Pair)

theorem symbol_bounds (x : Space) (w z : Sphere) :
    ‖P.b.value (x,w)‖ ≤ P.D ∧ ‖P.c.value (x,z)‖ ≤ P.D :=
  ⟨P.S1_b.value_le (zero_le_one.trans P.size) _,P.S1_c.value_le (zero_le_one.trans P.size) _⟩

theorem lapse_bounds (x : Space) (w z : Sphere) :
    P.G.a w x ∈ Icc (1/2:ℝ) (3/2) ∧ P.G.a z x ∈ Icc (1/2:ℝ) (3/2) :=
  ⟨P.g2.lapse_bounds w x,P.g2.lapse_bounds z x⟩

end StructuredSymbol.Pair
end Curvature.Initial
