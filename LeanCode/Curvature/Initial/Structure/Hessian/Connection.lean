import Curvature.Initial.LevelData

/-!
# Tangential connection of a regular level

Lemma 49.9(b) (`st:initial-angular:structure`). A smooth vector
field on a single leaf suffices. Use the actual induced connection
and the covariant derivative along the level inclusion.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Hypersurface (derivativeAlong)
open Hypersurface.Embedded (lifted)

theorem tangent_connection (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ Y : TangentField Plane (level U u s), ContMDiffAt J (J).tangent ∞ (T% Y) x →
    ∀ v : TangentSpace J x,
      derivativeAlong J I D.metric.toSmoothMetric (Subtype.val : level U u s → M)
        (lifted (Subtype.val : level U u s → M) Y) x v =
      D.incl s x ((D.riemannian s).vectorDerivative Y x v) -
        D.theta x.val (D.incl s x v) (D.incl s x (Y x)) • normal g u x.val := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro Y hY v
  have he := (D.hypersurface s).tangent_derivative hY v
  rw [D.form_eq,D.restrict_apply] at he
  exact he

theorem tangent_extension (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ Y : TangentField Plane (level U u s), ContMDiffAt J (J).tangent ∞ (T% Y) x →
    ∀ Z : TangentField V M, MDifferentiableAt I (I).tangent (T% Z) x.val →
    (∀ᶠ z in 𝓝 x, D.incl s z (Y z) = Z z.val) →
    ∀ v : TangentSpace J x,
      D.metric.vectorDerivative Z x.val (D.incl s x v) =
      D.incl s x ((D.riemannian s).vectorDerivative Y x v) -
        D.theta x.val (D.incl s x v) (D.incl s x (Y x)) • normal g u x.val := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro Y hY Z hZ he v
  have hh := D.tangent_connection s x Y hY v
  have h₁ := Hypersurface.derivativeAlong_extension (Z := Z)
    (Y := lifted (Subtype.val : level U u s → M) Y) D.metric.toSmoothMetric
    ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) x) hZ he v
  exact h₁.symm.trans hh

end Curvature.Initial.LocalLevels.Data
