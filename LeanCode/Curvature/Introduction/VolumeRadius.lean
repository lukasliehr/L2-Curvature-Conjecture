import Curvature.Harmonic.ComponentDistance
import Curvature.Harmonic.Chart

/-!
# Volume radius on a possibly disconnected or empty manifold

Definition 1.7 (`def:volume-radius`). The ambient ball uses extended
distance and is contained in the centre's component. The infimum and
the volume ratio retain infinite values.
-/

open MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

def volumeRadius (r : ℝ) : ℝ≥0∞ :=
  ⨅ p : M, ⨅ ρ : Ioc (0:ℝ) r, volumeMeasure hg (hg.spatialBall p ρ.val) /
    ENNReal.ofReal (ρ.val ^ 3)

namespace volumeRadius

variable {r : ℝ}

theorem radii_nonempty (hr : 0 < r) : Nonempty (Ioc (0:ℝ) r) := ⟨r, hr, le_rfl⟩

omit [SecondCountableTopology M] in
theorem ball (p : M) (ρ : Ioc (0:ℝ) r) :
    hg.spatialBall p ρ.val ⊆ connectedComponent p ∧ IsOpen (hg.spatialBall p ρ.val) ∧
    MeasurableSet (hg.spatialBall p ρ.val) ∧
    0 < ENNReal.ofReal (ρ.val ^ 3) ∧ ENNReal.ofReal (ρ.val ^ 3) < ⊤ :=
  ⟨hg.spatialBall_subset_component p _, hg.isOpen_spatialBall p _, hg.measurableSet_spatialBall p _,
    ENNReal.ofReal_pos.mpr (pow_pos ρ.property.1 _), ENNReal.ofReal_lt_top⟩

omit [T2Space M] in
theorem empty [IsEmpty M] (r : ℝ) : volumeRadius hg r = ⊤ := by simp [volumeRadius]

omit [T2Space M] in
theorem le_iff {v : ℝ≥0∞} : v ≤ volumeRadius hg r ↔
    ∀ p : M, ∀ ρ ∈ Ioc (0:ℝ) r,
      v * ENNReal.ofReal (ρ^3) ≤ volumeMeasure hg (hg.spatialBall p ρ) := by
  simp only [volumeRadius, le_iInf_iff, Subtype.forall]
  refine forall_congr' fun p => forall_congr' fun ρ => forall_congr' fun hρ => ?_
  exact ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hρ.1 _)).ne')
    (Or.inl ENNReal.ofReal_ne_top)

omit [T2Space M] in
theorem antitone : Antitone (volumeRadius hg) := by
  intro r s hrs
  exact (le_iff hg).mpr fun p ρ hρ =>
    (le_iff hg).mp le_rfl p ρ ⟨hρ.1,hρ.2.trans hrs⟩

end volumeRadius
end Curvature
