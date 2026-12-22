import Curvature.Optical.Massive.Commutator.Continuity
import Curvature.Optical.Massive.Commutator.Lists
import Curvature.Optical.Massive.Commutator.Parallel
import Curvature.Optical.Massive.Commutator.Realization

/-!
# Rotation of the connection in the parallel frame

Lemma `st:a16-massive:commutator`. The time connection is ordinary
time differentiation on the parallel lists, also on the extra slot.
The rotation matrix of the covector slots and the block contraction
are constant. The uniformity of a comparison with the Euclidean
metric plays no part here.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Commutator

open Sharp (X openSlab)
open CutTrace (Base Pair entry first second)
open SectionCurl.Commutator (strip D Z D_smooth)
open Sobolev (Gradient)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : Base}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "dt" => SectionCurl.Commutator.T
local notation "U" => ClosedData.cylinder 0 s X

theorem Q_expand (hz : z ∈ U) (i : Pair) :
    Q H i z = first H (H.Dt H.zeta) i z +
      (∑ j, K H i j z * first H H.zeta j z) +
      (∑ j, K H j j z) * first H H.kappaBar i z := by
  rw [Q, first, H.torsionQ_apply, H.dot_eq hz (H.ortho hz), H.tr_eq hz (H.ortho hz)]
  rfl

/-- The area form ε₀₁ = 1 acts on the first derivative slot. -/
def b (S : W →L[ℝ] W) (v : Pair → ℝ) (w : W) : Gradient 2 W :=
  WithLp.toLp 2 fun i => ((if i = 0 then v 1 else 0) - (if i = 1 then v 0 else 0)) • S w

theorem b_zero (S : W →L[ℝ] W) (v : Pair → ℝ) (w : W) : b S v w 0 = v 1 • S w := by
  simp [b]

theorem b_one (S : W →L[ℝ] W) (v : Pair → ℝ) (w : W) : b S v w 1 = -(v 0 • S w) := by
  simp [b]

def deformation (H : Hodge.Setting s E M) (z : Base) (G : Gradient 2 W) : Gradient 2 W :=
  WithLp.toLp 2 fun i => ∑ j, K H i j z • G j

theorem gradient (S : W →L[ℝ] W) {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) (hz : z ∈ U) :
    D J dt (grad H S F) z - grad H S (D J dt F) z =
      -deformation H z (grad H S F z) + b S (fun i => Q H i z) (F z) := by
  apply PiLp.ext
  intro i
  let L : Gradient 2 W →L[ℝ] W := PiLp.proj 2 (fun _ : Fin 2 => W) i
  have he : D J dt (row H S i F) z = D J dt (grad H S F) z i :=
    D_post («J» := J) L (grad_smooth H S hF) hz
  rw [PiLp.sub_apply, ← he]
  exact smooth H S hF hz i

variable [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] (B : Block W)

theorem block {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) (hz : z ∈ U) :
    let S := B.S.restrictScalars ℝ
    D J dt (fun y => B.A (grad H S F y)) z - B.A (grad H S (D J dt F) z) =
      B.A (-deformation H z (grad H S F z) + b S (fun i => Q H i z) (F z)) := by
  dsimp only
  rw [← gradient H _ hF hz]
  exact contract H _ (B.A.restrictScalars ℝ) hF hz

theorem block_distribution {F : Base → W} (hF : LocallyIntegrableOn F (openSlab s) volume) :
    let S := B.S.restrictScalars ℝ
    let A := B.A.restrictScalars ℝ
    let f := Weak.ordinary hF
    Weak.derivative dt (Weak.post A (Weak.grad H S f)) -
        Weak.post A (Weak.grad H S (Weak.derivative dt f)) =
      Weak.post A (Weak.derivative dt (Weak.grad H S f) -
        Weak.grad H S (Weak.derivative dt f)) :=
  Weak.contract H _ _ _

end Curvature.Optical.Massive.Commutator
