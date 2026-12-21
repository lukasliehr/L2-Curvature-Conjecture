import Curvature.Bel.Q
import Curvature.Bel.Q.Mixed
import Curvature.Bel.Q.Adjacent
import Curvature.Bel.Reconstruction

/-!
# Components in an oriented observer frame

Lemma 19.11 (`st:bel:Q-components`). No tensor symmetry of Q is used.
The two placements of the time slots are computed independently.
-/

open Module
noncomputable section

namespace Curvature.Bel

open WeylArray

theorem quadratic_components {F : Components} (h : WeylArray.IsWeyl F) :
    let q := quadratic F (WeylArray.leftDual F)
    let U := energy (E F) (H F)
    q 0 0 0 0 = U ∧ (∀ i : Spatial, q 0 0 0 i.succ = flux (E F) (H F) i) ∧
    ∀ i j : Spatial, q 0 0 i.succ j.succ = delta i j * U - 2 * stress (E F) (H F) i j ∧
      q 0 i.succ 0 j.succ = delta i j * U - 2 * stress (E F) (H F) i j := by
  dsimp only
  refine ⟨?_,fun i => ?_,fun i j => ⟨?_,?_⟩⟩
  · rw [quadratic_time h.toPairSkew h.dual.toPairSkew,h.dual_blocks.1]
  · have hd := part_flux h.dual i
    rw [h.dual_blocks.1,h.dual_blocks.2,flux_rotate] at hd
    simp only [quadratic,Pi.add_apply]
    linarith only [part_flux h i,hd]
  · have hn (A : Block) : blockLengthSq (-A) = blockLengthSq A := by simp [blockLengthSq]
    simp only [quadratic,Pi.add_apply,part_adjacent h,part_adjacent h.dual,h.dual_blocks.1,
      h.dual_blocks.2,hn,neg_mul, mul_neg,neg_neg,energy,stress,Matrix.add_apply]
    ring
  · simp only [quadratic,Pi.add_apply,part_mixed h,part_mixed h.dual,h.dual_blocks.1,
      energy,stress,Matrix.add_apply]
    ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {o : Orientation ℝ V Slot}
    {F : Tensor V 0 4}

theorem Q_components (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) :
    let q := entries b (Q L o F)
    let A := E (entries b F)
    let D := E (entries b (Bel.leftDual L o F))
    let U := energy A D
    q 0 0 0 0 = U ∧ (∀ i : Spatial, q 0 0 0 i.succ = flux A D i) ∧
    ∀ i j : Spatial, q 0 0 i.succ j.succ = delta i j * U - 2 * stress A D i j ∧
      q 0 i.succ 0 j.succ = delta i j * U - 2 * stress A D i j := by
  rw [Q_frame o hb,entries_leftDual hb ho,(h.entries hb).dual_blocks.1]
  exact quadratic_components (h.entries hb)

end Curvature.Bel
