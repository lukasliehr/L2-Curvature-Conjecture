import Curvature.Weighted.Elliptic.Forward
import Curvature.Weighted.Elliptic.Solution
import Curvature.Weighted.Elliptic.Critical.Weak

/-!
# Uniqueness at the central weight

Step 5 of Theorem 16.25. It suffices for the source to have finite
weighted L² norm. Every H² solution agrees with the unique element
of the energy completion, even when the representative is changed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f u : M → ℝ} (hV : A.Potential V)
    {R : ℝ} {C : ℝ≥0∞} {b : A.Energy}

theorem source_iff (f : M → ℝ) :
    A.MemScalar 0 (-5/2) f ↔ A.EnergySource f := by
  rw [A.scalar_zero]
  simp only [show (-(-5/2:ℝ)-3/2)=1 by norm_num,Real.rpow_one]
  rfl

theorem source_repr (y : A.Space 0 (-5/2)) : A.EnergySource (A.repr y) :=
  (A.source_iff _).mp (A.mem_repr (by decide : 0 ≤ 2) y)

theorem source_bound_repr (y : A.Space 0 (-5/2)) :
    A.sourceSize (A.repr y) ≤ (A.sourceCost A.Λ (-5/2)).toReal * ‖y‖ := by
  have he := A.source_reverse (-5/2) ((A.mem_repr (by decide : 0 ≤ 2) y).1.measurable hg)
  simp only [show (-(-5/2:ℝ)-3/2)=1 by norm_num,Real.rpow_one,← A.norm_eq y] at he
  simpa only [ENNReal.toReal_mul,toReal_enorm] using!
    ENNReal.toReal_mono (ENNReal.mul_ne_top (A.sourceCost_finite _ _).ne enorm_lt_top.ne) he

def energyInverse (hV : A.Potential V) (hf : A.EnergySource f) : A.Energy :=
  A.solve hV.weighted (.of_forall hV.nonneg) hf

theorem energyInverse_spec (hf : A.EnergySource f) :
    A.EnergySolution V f (A.energyInverse hV hf) :=
  A.solve_spec _ _ _

theorem unique_value (hf : A.EnergySource f) (hu : A.MemScalar 2 (-1/2) u)
    (he : f =ᵐ[A.μ] operator hg V u) : ⇑(A.energyInverse hV hf).value =ᵐ[A.μ] u := by
  obtain ⟨z,hz,_⟩ := A.central_energy A.sobolev hu
  have h₀ : A.EnergySolution V f z := by
    refine A.energy_of_operator hV hf z (hu.1.congr hz.symm) ?_
    exact he.trans (operator_congr hg (A.source_local hV.weighted).1 hu.1 EventuallyEq.rfl hz.symm)
  have heq : z = A.energyInverse hV hf :=
    A.solve_unique hV.weighted (.of_forall hV.nonneg) hf h₀
  rwa [← heq]

theorem J_value {x : A.Space 2 (-1/2)} {y : A.Space 0 (-5/2)} (he : A.J hV x = y) :
    ⇑(A.energyInverse hV (A.source_repr y)).value =ᵐ[A.μ] A.repr x := by
  apply A.unique_value hV _ (A.mem_repr le_rfl x)
  rw [← he]
  exact A.J_repr hV x

theorem J_injective : Function.Injective (A.J hV) := by
  intro x y he
  exact A.space_ext ((A.J_value hV he).symm.trans (A.J_value hV (x := y) rfl))

end AtlasData
end Curvature.Weighted.Elliptic
