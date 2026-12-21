import Curvature.Fourier.ProductL2.Completion
import Curvature.Measure.ProductVolume

/-!
# Product representatives for Bochner L²

Part 1, `st:fourier:product-L2`. The isometry `equiv` and the norm
formula `norm_sq` hold in particular for separable real and complex
Hilbert spaces. For Euclidean products the Borel volume identifications
are `measurePreserving_concat` and `measurePreserving_prependTime_restrict`.
The completed isometry uses the completion of the full product as source.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Fourier.ProductL2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [SeparableSpace E] {μ : Measure X} {ν : Measure Y}

section Measurable

variable [MeasurableSpace E] [BorelSpace E] [SeparableSpace (Lp ℝ 2 ν)]

theorem measurable_slice [SFinite ν] {f : X × Y → E} (hf : Measurable f) :
    StronglyMeasurable (slice ν f) :=
  stronglyMeasurable_slice ν hf.stronglyMeasurable

/-- No integrability of the given map to the slice space is required. -/
theorem joint_measurable [CompleteSpace E] {F : X → Lp E 2 ν} (hf : AEStronglyMeasurable F μ) :
    ∃ f : X × Y → E, Measurable f ∧ ∀ᵐ x ∂μ,
      MemLp (fun y => f (x,y)) 2 ν ∧ slice ν f x = F x := by
  obtain ⟨f,hm,he⟩ := joint_ae hf
  refine ⟨f,hm.measurable,?_⟩
  filter_upwards [he] with x hx using
    ⟨(Lp.memLp (F x)).ae_eq hx.symm, slice_of_ae hx⟩

end Measurable

section Euclidean

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E]

local notation "vol" d => (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Product volume on two Euclidean factors, in the original coordinate order. -/
def euclidean (a b : ℕ) :
    Lp E 2 ((vol a).prod (vol b)) ≃ₗᵢ[𝕜] Lp (Lp E 2 (vol b)) 2 (vol a) := by
  letI := (separable_euclidean_L2 b ℝ).1
  exact equiv 𝕜 _ _

def euclidean_completed (a b : ℕ) :
    Lp E 2 ((vol a).prod (vol b)).completion ≃ₗᵢ[𝕜]
      Lp (Lp E 2 (vol b).completion) 2 (vol a).completion := by
  letI := (separable_euclidean_L2 b ℝ).1
  exact completedEquiv 𝕜 _ _

/-- In particular, I may be any Borel interval, including a singleton or
the empty set. These cases use the same zero restricted measure. -/
def interval (I : Set ℝ) (b : ℕ) :
    Lp E 2 ((volume.restrict I).prod (vol b)) ≃ₗᵢ[𝕜]
      Lp (Lp E 2 (vol b)) 2 (volume.restrict I) := by
  letI := (separable_euclidean_L2 b ℝ).1
  exact equiv 𝕜 _ _

def interval_completed (I : Set ℝ) (b : ℕ) :
    Lp E 2 ((volume.restrict I).prod (vol b)).completion ≃ₗᵢ[𝕜]
      Lp (Lp E 2 (vol b).completion) 2 (volume.restrict I).completion := by
  letI := (separable_euclidean_L2 b ℝ).1
  exact completedEquiv 𝕜 _ _

end Euclidean
end Curvature.Fourier.ProductL2
