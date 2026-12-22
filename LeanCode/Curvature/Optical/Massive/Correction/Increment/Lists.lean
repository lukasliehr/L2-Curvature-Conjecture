import Curvature.Optical.Massive.Correction.Increment.Jet

/-!
# The value and derivative of a corrected gradient list
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open Sobolev (Gradient)
open CutTrace (Base Pair)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : Base}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (D : Block W)

local notation "U" => ClosedData.cylinder 0 s X

def rows (w : W) (p : Gradient 2 W) (z : Base) : Gradient 2 W :=
  WithLp.toLp 2 fun i => covariant H D i w p z

def values (w : W) (p : Gradient 2 W) (z : Base) : Gradient 2 W :=
  WithLp.toLp 2 fun i => corrected H D i w p z

def rates (w : W) (p : Gradient 2 W) (z : Base) : Gradient 2 W :=
  WithLp.toLp 2 fun i => rate H D i w p z

theorem rates_smooth (w : W) (p : Gradient 2 W) :
    ContDiffOn ℝ ∞ (rates H D w p) U :=
  (contDiffOn_piLp 2).mpr fun i => rate_smooth H D i w p

theorem derivative (hz : z ∈ U) (w : W) (p : Gradient 2 W) :
    HasDerivWithinAt (fun t => values H D w p (t,z.2)) (rates H D w p z) (Icc 0 s) z.1 := by
  have hd : HasDerivWithinAt (fun t => (values H D w p (t,z.2)).ofLp)
      (rates H D w p z).ofLp (Icc 0 s) z.1 :=
    hasDerivWithinAt_pi.mpr fun i => corrected_time H D hz i w p
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => W)).symm
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt z.1 hd

end Curvature.Optical.Massive.Correction.Increment
