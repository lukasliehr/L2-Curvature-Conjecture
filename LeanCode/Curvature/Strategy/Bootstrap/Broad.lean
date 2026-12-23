import Curvature.Atoms.WeakRegular
import Curvature.Strategy.Bootstrap.Quantities

/-!
# The broad convention for the bootstrap quantities

For `st:strategyoftheproof:bootstrap`. The faces are all weakly regular null hypersurfaces of a
prefix in the sense of `st:strategyoftheproof:weakly-regular`. A past-side region of a face over
`[0,a]` is the closure of a relatively open subset of the prefix whose relative frontier is the
face. Near the face it is a sublevel of a smooth function with differential a negative multiple
of the covector of the generator, so that the outward conormal is a positive multiple of `-L♭`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open DivCurl (arrayNorm)

local notation "A₄" => 𝓡∂ 4

universe u

/-- An embedded null hypersurface of a framed slab over the times `[r,a]`, with boundary in the
two caps. The carrier is an arbitrary type. -/
structure Face (S : Slab.{u}) (r a : ℝ) where
  H : Type u
  [topology : TopologicalSpace H]
  [charts : ChartedSpace (EuclideanHalfSpace 3) H]
  [manifold : IsManifold (𝓡∂ 3) ∞ H]
  [measurable : MeasurableSpace H]
  [borel : BorelSpace H]
  map : H → S.M
  null : Atoms.NullFace (𝓡∂ 4) S.g S.t r a map

namespace Face

attribute [instance] topology charts manifold measurable borel

variable {S : Slab.{u}} {r a : ℝ} (F : Face S r a)

instance : T2Space F.H := F.null.embedding.t2Space

instance : SecondCountableTopology F.H := F.null.embedding.secondCountableTopology

/-- The two tests for the class of weakly regular faces with constant `C`. -/
def WeakRegular (C : ℝ) : Prop := F.null.WeakRegular C

/-- The curvature flux `‖R·L‖` in `L²` of the face, for the normalized future generator. -/
def flux : ℝ≥0∞ :=
  eLpNorm (fun p => arrayNorm (S.RL (F.map p) (F.null.L p))) 2 F.null.faceMeasure

/-- The norm in `L²` of the face of the gradient along the sections. -/
def angular (φ : S.M → ℝ) : ℝ≥0∞ :=
  eLpNorm (F.null.sectionGradient (φ ∘ F.map)) 2 F.null.faceMeasure

/-- The region `Ω` lies on the past side of the face and has no other lateral face. -/
structure PastSide (F : Face S 0 a) (Ω : Set S.M) : Prop where
  core : ∃ U : Set S.M, IsOpen U ∧ Ω = closure (U ∩ S.cut a)
  lateral : ∀ p ∈ S.cut a, p ∈ range F.map ↔ p ∈ Ω ∧ Ω ∉ 𝓝[S.cut a] p
  conormal : ∀ q : F.H, ∃ (W : Set S.M) (f : S.M → ℝ), IsOpen W ∧ F.map q ∈ W ∧
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ f W ∧ (∀ p ∈ W ∩ S.cut a, p ∈ Ω ↔ f p ≤ 0) ∧
    ∀ q', F.map q' ∈ W → ∃ c > 0, ∀ v : TangentSpace (𝓡∂ 4) (F.map q'),
      mvfderiv (𝓡∂ 4) f (F.map q') v = c * -S.g (F.map q') (F.null.L q') v

/-- Regions of a face over `[0,a]` lie in the prefix. -/
theorem PastSide.subset {F : Face S 0 a} {Ω : Set S.M} (h : F.PastSide Ω) : Ω ⊆ S.cut a := by
  obtain ⟨U,-,rfl⟩ := h.core
  exact closure_minimal inter_subset_right
    (isClosed_Icc.preimage S.maximal.clock_smooth.continuous)

end Face

/-- The norms and regions of the broad convention with the constant `C` of weak regularity. -/
def broadTests (C : ℝ) (S : Slab.{u}) : Tests S where
  flux := ⨆ (F : Face S 0 S.τ) (_ : F.WeakRegular C), F.flux
  angular φ := ⨆ (F : Face S 0 S.τ) (_ : F.WeakRegular C), F.angular φ
  energy φ := S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.grad fun _ : Unit => φ))
  regions := {Ω | ∃ a, 0 < a ∧ a ≤ S.τ ∧
    (Ω = S.cut a ∨ ∃ F : Face S 0 a, F.WeakRegular C ∧ F.PastSide Ω)}
  covered := ∀ a, 0 < a → a ≤ S.τ → ∀ F : Face S 0 a, F.WeakRegular C → ∃ Ω, F.PastSide Ω

end Curvature.Strategy
