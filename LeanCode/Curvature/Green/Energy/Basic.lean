import Curvature.Green.Weak.Basic

/-!
# Geometric interpretation of the energy tests

For `st:green:conventions` (6) and `st:green:standing` use the
compact-test Sobolev bound and the energy graph of the manifold
identification. The energy differential and its norm are expressed
using the cotangent metric, independently of the chosen frame.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green.Energy

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

omit [T2Space M] in
theorem standing_iff :
    SobolevBound hg S ↔ 0 ≤ S ∧ ∀ t : tests M, (eLpNorm t.val 6 (volumeMeasure hg)).toReal ≤
      S * (eLpNorm (covectorLength g (mvfderiv I t.val)) 2 (volumeMeasure hg)).toReal := by
  have he (f : M → ℝ) :
      covectorLength g (mvfderiv I f) =
      fun x => Real.sqrt (g x (gradient I g f x) (gradient I g f x)) :=
    funext fun _ => covectorLength_eq hg _ _
  simp only [he,SobolevBound]

variable (h : SobolevBound hg S)

abbrev test (h : SobolevBound hg S) : tests M →ₗ[ℝ] Space h :=
  EnergySpace.test (data hg (frame hg) h)

theorem test_dense : DenseRange (test h) := EnergySpace.test_dense _

theorem test_value (t : tests M) : ⇑(test h t).value =ᵐ[volumeMeasure hg] t.val :=
  EnergySpace.test_value_ae _ _

theorem test_covector (t : tests M) :
    ∀ᵐ x ∂volumeMeasure hg, covector (test h t) x = mvfderiv I t.val x := by
  filter_upwards [EnergySpace.test_differential_ae (data hg (frame hg) h) t] with x hx
  rw [covector,hx]
  exact ContinuousLinearMap.ext (evaluate_d hg (frame hg) t.val x)

theorem test_raised (t : tests M) :
    ∀ᵐ x ∂volumeMeasure hg, raised (test h t) x = gradient I g t.val x := by
  filter_upwards [test_covector h t] with x hx
  rw [raised_eq,hx]
  rfl

variable {h}

theorem length (u : Space h) (x : M) :
    covectorLength g (covector u) x = ‖u.differential x‖ := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  rw [covectorLength_eq hg,sharp,← raised_eq,← hg.tangent_norm]
  exact ((frame hg).iso x).symm.norm_map _

theorem differential_mem (u : Space h) :
    MemLp (covectorLength g (covector u)) 2 (volumeMeasure hg) := by
  rw [show covectorLength g (covector u) = fun x => ‖u.differential x‖ from funext (length u)]
  exact (Lp.memLp u.differential).norm

theorem norm_eq (u : Space h) :
    ‖u‖ = (eLpNorm (covectorLength g (covector u)) 2 (volumeMeasure hg)).toReal := by
  rw [show covectorLength g (covector u) = fun x => ‖u.differential x‖ from funext (length u),
    eLpNorm_norm,← Lp.norm_def,EnergySpace.norm_differential]

theorem sobolev (u : Space h) :
    ‖u.value‖ ≤ S * (eLpNorm (covectorLength g (covector u)) 2 (volumeMeasure hg)).toReal := by
  rw [← norm_eq]
  exact u.sobolev

theorem pair_integral (u v : Space h) :
    ⟪u,v⟫ = ∫ x, pair g (covector u) (covector v) x ∂volumeMeasure hg := by
  rw [energy_pair]
  exact integral_congr_ae (.of_forall fun x => by
    rw [pair_eq hg,sharp,sharp,← raised_eq,← raised_eq])

end Curvature.Green.Energy
