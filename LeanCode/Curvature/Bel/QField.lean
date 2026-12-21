import Curvature.Bel.QComponents

/-!
# Bel–Robinson field and observer energy

Definition 19.9. Pointwise evaluation on four copies
of the observer gives the same energy in every oriented adapted
frame. The contraction uses the original time direction.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Bel

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot} {F : Tensor V 0 4}

def energyAt (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (F : Tensor V 0 4) (T : V) :
    ℝ := value (Q L o F) T T T T

theorem energy_frame (h : IsWeyl L F) {b : Basis Slot ℝ V}
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (ho : b.orientation = o) {T : V}
    (ht : b 0 = T) :
    energyAt L o F T =
      energy (WeylArray.E (entries b F)) (WeylArray.E (entries b (leftDual L o F))) := by
  rw [energyAt,← ht,← entries_apply]
  exact (Q_components h hb ho).1

end Fibre

local notation "I" => 𝓘(ℝ, Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] {g : BilinearField I M}

def QField (hg : IsLorentzian I g) (o : SpaceOrientation M) (W : Tensor.Field Model M 0 4) :
    Tensor.Field Model M 0 4 := fun p =>
  letI := tangent_finite I p
  Q (hg.flat p) (o.fibre p) (W p)

end Curvature.Bel
