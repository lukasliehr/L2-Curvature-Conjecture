import Curvature.Bel.NullCancellation.Invariant
import Curvature.Bel.NullCancellation.Rows

/-!
# Changing the transverse calculation to an adapted frame

Lemma 19.15 (`sc:bel:null-cancellation`). The observer square sum
equals the spatial square sum in either frame. On the final axis,
the latter reduces to the first two rows of the pressure matrix.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel.NullCancellation
open DivCurl

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem transverse_axis (b : Basis Slot ℝ V) (P : Components) :
    blockNorm (transverse P (spatialCoords b (b 3))) ^ 2 =
      (∑ i : Spatial, P 1 i.succ 0 0 ^ 2) + ∑ i : Spatial, P 2 i.succ 0 0 ^ 2 := by
  have he (r i : Spatial) : transverse P (spatialCoords b (b 3)) r i =
      ∑ j : Spatial, WeylArray.epsilon j 2 r * P j.succ i.succ 0 0 := by
    have hc (m : Spatial) : spatialCoords b (b 3) m = if m = 2 then 1 else 0 := by
      fin_cases m <;> simp +decide [spatialCoords]
    simp [transverse,hc,mul_ite,ite_mul]
  have h₀ (i : Spatial) : transverse P (spatialCoords b (b 3)) 0 i = P 2 i.succ 0 0 := by
    rw [he,Fin.sum_univ_three]
    simp +decide [WeylArray.epsilon]
  have h₁ (i : Spatial) : transverse P (spatialCoords b (b 3)) 1 i = -P 1 i.succ 0 0 := by
    rw [he,Fin.sum_univ_three]
    simp +decide [WeylArray.epsilon]
  have h₂ (i : Spatial) : transverse P (spatialCoords b (b 3)) 2 i = 0 := by
    rw [he,Fin.sum_univ_three]
    simp +decide [WeylArray.epsilon]
  rw [blockNorm_sq,Fin.sum_univ_three]
  simp [h₀,h₁,h₂,add_comm]

variable [FiniteDimensional ℝ V] {b : Basis Slot ℝ V} {w : Orientation ℝ V Slot}
    {L : V ≃ₗ[ℝ] Dual ℝ V} {F : Tensor V 0 4}

theorem axis_bound (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = w) :
    blockNorm (transverse (entries b (Q L w F)) (spatialCoords b (b 3))) ^ 2 ≤
      12 * energy (WeylArray.E (entries b F)) (WeylArray.H (entries b F)) *
        Null.density b F L w := by
  have he := Q_components h hb ho
  rw [entries_leftDual hb ho,(h.entries hb).dual_blocks.1] at he
  rw [transverse_axis,Null.density_eq h hb ho]
  obtain ⟨_,ha,hd,_⟩ := (h.entries hb).decomposition
  refine pressure_bound ha hd (fun i j => entries b (Q L w F) i.succ j.succ 0 0) ?_
  intro i j
  rw [(Q_pairs_frame h hb w).exchange]
  exact (he.2.2 i j).1

end Fibre

section Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}

theorem transverse_norm (h : TFrame o w T b) (hg : IsLorentzian I g)
    (N : TangentSpace I p) (P : Tensor (TangentSpace I p) 0 4) :
    letI := tangent_finite I p
    hg.observerNorm h.future.2 (bilinear (hg.flat p) w T N P) ^ 2 =
      blockNorm (transverse (entries b P) (spatialCoords b N)) ^ 2 := by
  letI := tangent_finite I p
  let A := bilinear (hg.flat p) w T N P
  have hb : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := h.frame
  have h₀ (i : Slot) : Maxwell.form b A 0 i = 0 := by
    unfold A
    rw [← h.head]
    exact (time_rows hb h.positive N P i).1
  have h₁ (i : Slot) : Maxwell.form b A i 0 = 0 := by
    unfold A
    rw [← h.head]
    exact (time_rows hb h.positive N P i).2
  have hs (r i : Spatial) : Maxwell.form b A r.succ i.succ =
      transverse (entries b P) (spatialCoords b N) r i := by
    unfold A
    rw [← h.head]
    exact spatial_rows hb h.positive N P r i
  have hh (i j : Slot) : Tensor.components b 0 2 A
      (Fin.elim0,Fin.cons i (Fin.cons j Fin.elim0)) = Maxwell.form b A i j := by
    rw [show Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → Slot)) = ![i,j] by
      funext a; fin_cases a <;> rfl]
    rfl
  change hg.observerNorm h.future.2 A ^ 2 = _
  rw [h.observer hg,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,blockNorm_sq]
  simp only [sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0,hh]
  simp [WeylArray.sum_slots,h₀,h₁,hs]

end Observer
end Curvature.Bel.NullCancellation
