import Curvature.ScalarRegion.Energy.Bulk
import Curvature.ScalarRegion.Energy.Graph

/-!
# Value, energy and flux on a scalar cut

Lemma 124.7 (`st:fm187-1:cut-energy`). The proof needs only the
local frame properties of the reference slab, its lapse bound and
the upper bound on the width. Every phase is defined on a relative
neighbourhood of the whole comparison region and may have its own
neighbourhood. No size is assumed finite before applying the cut
inequality.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

namespace Frame

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {ι : Type*} (H : ι → Optical R R.last)

theorem value_estimate :
    Z.V.toReal ≤ Real.sqrt (2 * R.tilt) * Z.I.toReal + 2 * (F.E Z).toReal := by
  have h := Z.value_bound.2.trans (add_le_add_right (F.value_bulk Z) (R.tilt * Z.I.toReal ^ 2))
  have ht := Field.tilt_pos R
  apply le_of_sq_le_sq _ (by positivity)
  have hs : (Real.sqrt (2 * R.tilt))^2 = 2 * R.tilt := Real.sq_sqrt (by positivity)
  rw [add_sq,mul_pow,hs]
  have hp : 0 ≤ Real.sqrt (2 * R.tilt) * Z.I.toReal * (F.E Z).toReal := by positivity
  linarith only [h,hp,sq_nonneg (Z.V.toReal - 2 * (F.E Z).toReal)]

theorem energy_estimate :
    max ((F.E Z).toReal ^ 2) ((F.flux Z H).toReal ^ 2) ≤
      2 * R.tilt * Z.I.toReal ^ 2 +
      2 * ((F.G₁ Z).toReal + ∑ j, (F.Kj Z j).toReal) * (F.E Z).toReal +
      2 * F.Aacc.toReal * (F.E Z).toReal ^ 2 := by
  refine (max_le (F.top_bound Z).2 (F.flux_bound Z H).2).trans ?_
  unfold Field.bound
  linarith only [F.energy_bulk Z]

end Frame

theorem cut_energy {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {ι : Type*} (H : ι → Optical R R.last) :
    Z.I < ⊤ ∧ Z.V < ⊤ ∧ F.E Z < ⊤ ∧ F.flux Z H < ⊤ ∧
    F.G₁ Z < ⊤ ∧ F.Aacc < ⊤ ∧ (∀ j, F.Kj Z j < ⊤) ∧
    Z.V.toReal ≤ Real.sqrt (2 * R.tilt) * Z.I.toReal + 2 * (F.E Z).toReal ∧
    max ((F.E Z).toReal ^ 2) ((F.flux Z H).toReal ^ 2) ≤
      2 * R.tilt * Z.I.toReal ^ 2 +
      2 * ((F.G₁ Z).toReal + ∑ j, (F.Kj Z j).toReal) * (F.E Z).toReal +
      2 * F.Aacc.toReal * (F.E Z).toReal ^ 2 :=
  ⟨Z.finite_input.1,Z.value_bound.1,(F.top_bound Z).1,(F.flux_bound Z H).1,
    (F.square_source Z).time_size.1,F.finite_acc.1,fun j => (F.square_contraction Z j).bulk.1,
    F.value_estimate Z,F.energy_estimate Z H⟩

end Curvature.ScalarRegion
