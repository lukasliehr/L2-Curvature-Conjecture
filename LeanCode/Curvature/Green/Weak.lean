import Curvature.Green.Weak.Euclidean
import Curvature.Green.Weak.Tests
import Curvature.Green.Weak.Unique

/-!
# Weak differentials and local H¹ membership

The tuple of weak chart partials in `st:green:conventions` (3) has
the Euclidean square-sum norm. The intrinsic local H¹ definition
gives both the scalar and the individual chart bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {O U : Set M} {f : M → ℝ} {q : Covector M} {χ : OpenPartialHomeomorph M X}

theorem WeakDifferential.gradient (h : WeakDifferential hg O f q)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hs : χ.source ⊆ O) :
    Sobolev.HasWeakGradient ⟨χ.target,χ.open_target⟩ (f ∘ χ.symm) (entries χ q) :=
  ⟨(h.chart χ hχ hs 0).source,h.chart χ hχ hs⟩

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem entries_norm_sq (χ : OpenPartialHomeomorph M X) (q : Covector M) (y : X) :
    ‖entries χ q y‖ ^ 2 = ∑ i, ‖entries χ q y i‖ ^ 2 :=
  Sobolev.gradient_norm_sq _

theorem HasH1Loc.mono (h : HasH1Loc hg O f q) (hu : IsOpen U) (hs : U ⊆ O) :
    HasH1Loc hg U f q :=
  ⟨h.toWeakDifferential.mono hu hs,h.value_two.mono hs,h.differential_two.mono hs⟩

theorem H1Loc.mono (h : H1Loc hg O f) (hu : IsOpen U) (hs : U ⊆ O) :
    H1Loc hg U f := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,hq.mono hu hs⟩

theorem HasH1Loc.chartL2 [T2Space M] (h : HasH1Loc hg O f q)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hs : χ.source ⊆ O) :
    LocalLp volume χ.target 2 (f ∘ χ.symm) ∧
      ∀ i, LocalLp volume χ.target 2 (fun y => entries χ q y i) :=
  ⟨h.value_two.chart hχ hs,h.differential_two.chart hχ hs⟩

end Curvature.Green
