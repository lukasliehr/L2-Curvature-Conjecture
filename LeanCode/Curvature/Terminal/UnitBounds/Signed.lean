import Curvature.LowReference.ExportGeometry.Statement
import Curvature.LowReference.ExportTransfer.Statement
import Curvature.Registration.UnitAtoms.Bounds

/-!
# The signed fields (1), (2), (3) and (5) of a member

Step 2 of `st:a21-terminal-packet:actual`. The geometry lemma `st:fd180-6:geometry` gives the bounds
(R1), (R2) and (R3) of an export with the constant `C_ph`, and the Cartan lemma `st:fd180-7:cartan`
gives the bounds of the potential and of the error with the constant `C_ca`. For
`M ≥ 4(C_ph + C_ca)` they contain all controls of `st:fm188-1:signed-reference`. Signed field (2)
costs `4C_ph η`, the supremum of the slice budget costs `(C_ca + C_ph)η`, and the comparison two of
the leaf metrics implies the comparison with M.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.UnitBounds

open Harmonic (X)
open Registration (UnitPhase UnitSlab)

variable {terminal : Bool} {R : UnitSlab terminal} {ph : Fin 2 → UnitPhase R}

theorem sobolev_mono {K M : ℝ} (h : R.sobolev K) (hM : K ≤ M) : R.sobolev M :=
  fun s w hw hc => (h s w hw hc).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hM) _)

theorem comparable_mono {K M : ℝ} (h : R.Comparable K) (hK : 0 < K) (hM : K ≤ M) :
    R.Comparable M :=
  fun r x v => ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hK hM) (sq_nonneg _)).trans (h r x v).1,
    (h r x v).2.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))⟩

/-- All controls of `st:fm188-1:signed-reference` from the bounds of `st:fd180-6:geometry` and
`st:fd180-7:cartan`. -/
theorem signed_bounds {Cph Cca M η : ℝ} (g : R.GeometryBounds ph Cph η)
    (h : R.CartanBounds Cca η) (hCa : 1 ≤ Cca) (hM : 4 * (Cph + Cca) ≤ M) :
    R.SignedBounds ph M η := by
  have h₀ : 0 ≤ η := g.size.1.le
  have h₁ : 2 ≤ Cph := g.constant
  have hη : η^2 ≤ η := by
    rw [sq]
    exact mul_le_of_le_one_left h₀ g.size.2
  have hs : ENNReal.ofReal (Cca * η^2) ≤ ENNReal.ofReal (M * η^2) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  exact {
    lapse := fun p => (g.lapse_range p).1
    low := g.low.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h₀))
    phase := fun i => (g.phase i).mono (by linarith) h₀ (by linarith)
    potential := h.potential
    energy := h.energy
    remainder := h.remainder.trans hs
    slice := iSup_le fun s => by
      refine ((h.slice s).trans (add_le_add le_rfl (g.ricci s))).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) h₀) (mul_nonneg (by linarith) h₀),
        ← add_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h₀)
    sobolev := sobolev_mono h.sobolev (by linarith)
    derivative := h.derivative.trans hs
    mixed := h.mixed.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (by linarith) hη (sq_nonneg _) (by linarith))) }

/-- The comparison of the terminal slab with M. -/
theorem signed_comparable {Cph M η : ℝ} (g : R.GeometryBounds ph Cph η) (hM : Cph ≤ M) :
    R.Comparable M :=
  comparable_mono g.comparable two_pos (g.constant.trans hM)

end Curvature.Terminal.UnitBounds
