import Curvature.Optical.Hodge.Operators.Formula
import Curvature.Optical.Hodge.Operators.Distribution

/-!
# The massive Hodge operator on a smooth comparable plane

Definition `st:hodge:operators`. The two entries have the full
orthonormal tensor norm and the area inner product is read with the
first argument linear. `framed` supplies a global orthonormal frame
for any such metric, and an existing frame can be used directly.
The compact-core operator is `block₂.core`, its massive shift is
`block₂.M₀`, and the closure, shift, inverse and differentiated inverse
are `block₂.closed`, `block₂.M`, `block₂.B`, and `block₂.R`.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 500000

theorem block₂_core (L : Coordinates) {z w : Area L W₂} :
    (z,w) ∈ (block₂.core L).graph ↔
      ∃ u : X → W₂, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ⇑z =ᵐ[L.area] u ∧
        ⇑w =ᵐ[L.area] fun x => (√2 : ℝ) • (WithLp.toLp 2
          (D₂Star L (fun y => (u y).ofLp.2) x,D₂ L (fun y => (u y).ofLp.1) x) : W₂) := by
  rw [block₂.mem_graph_core]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [show block₂.expr L u = _ from funext (fun x =>
    block₂_expr L (hu.differentiable (by simp) x))]

namespace Block

open Heat.Parameter (Time)
open Sobolev.VectorDistribution (Space)

variable {s : ℝ} {K : Time s → ℝ} {N : Time s → ℝ≥0∞}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (D : Block W)
    (L : ∀ t, Leaf (K t) (N t))
    (hc : ∀ t, (D.core (L t)).IsClosable)
    (hb : ∀ t, Function.Bijective (D.M (L t) (hc t)))

/-- Slice action, with no change of the specified values on either cap. -/
def slabB (u : ∀ t, Area (L t) W) (t : Time s) : Area (L t) W :=
  D.B (L t) (hc t) (hb t) (u t)

def slabR (u : ∀ t, Area (L t) W) (t : Time s) : Fin 2 → Space 2 ℂ W :=
  D.R (L t) (hc t) (hb t) (u t)

theorem slabR_apply (u : ∀ t, Area (L t) W) (t : Time s) (i : Fin 2) :
    D.slabR L hc hb u t i = D.weakGrad (L t) i
      (localClass (L t) (D.slabB L hc hb u t)) := rfl

end Block
end Curvature.Optical.Massive
