import Curvature.Introduction.Development.VolumeContinuity.Exterior
import Curvature.Introduction.Development.VolumeContinuity.Infimum

/-!
# Continuity of the unit volume radius

Lemma `st:fd208-1:volume-continuity`. Work on the fixed labels, where
maximality makes the volume independent of time. The metric components
of the normal product are already jointly continuous, so no additional
regularity of the clock is needed. The isometries of full slices
identify the resulting infima with the requested leaf radii.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem label_jointly_continuous :
    volumeRadius.JointlyContinuous (fun s : J => d.product.metric s.val) := by
  intro χ hχ
  have hc : ContinuousOn (d.product.G χ) (J.carrier ×ˢ χ.target) :=
    fun z hz => d.product.G_continuous d.space hχ hz
  let q := fun z : J × X => (z.1.val,z.2)
  have ht : Continuous q :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo q (univ ×ˢ χ.target) (J.carrier ×ˢ χ.target) :=
    fun z hz => ⟨z.1.property,hz.2⟩
  change ContinuousOn (d.product.G χ ∘ q) (univ ×ˢ χ.target)
  exact hc.comp ht.continuousOn hm

variable [MeasurableSpace M] [BorelSpace M]

theorem volume_continuity (ha : d.Admissible) :
    (∀ s : J, 0 < d.radius s ∧ d.radius s < ⊤) ∧
    Continuous (fun s : J => (d.radius s).toReal) := by
  have h := volumeRadius.continuous_of_exterior
    (G := fun s : J => d.product.metric s.val) (d.product.riemannian d.space)
    d.label_complete d.label_jointly_continuous d.volume_eq (d.exterior_ratios ha)
  simpa only [d.label_radius] using h

end Curvature.Development
