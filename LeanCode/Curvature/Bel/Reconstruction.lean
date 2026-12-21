import Curvature.Bel.Conventions
import Curvature.Bel.Frame
import Curvature.Bel.Reconstruction.Dual
import Curvature.DivCurl.Components.Observer

/-!
# Electric and magnetic reconstruction

Lemma 19.7 (`sc:bel:reconstruction`). The magnetic form is the
electric form of the left dual. For Weyl tensors this equals the
upper-right block used for the Cartan calculation. All tensor identities
below act on the original fibre, including points lying on a face.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Bel
open Tensor Tensor.WeightedContractions

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {o : Orientation ℝ V Slot}
    {F : Tensor V 0 4}

theorem entries_leftDual (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (F : Tensor V 0 4) :
    entries b (leftDual L o F) = WeylArray.leftDual (entries b F) := by
  funext a c d e
  have he (i j : Slot) : Fin.cons i (Fin.cons j ![d,e]) = (![i,j,d,e] : Slot → Slot) := by
    funext k; fin_cases k <;> rfl
  rw [WeylArray.leftDual_apply,entries,← he a c,leftDual_frame hb]
  simp only [volume_entry hb ho,he,entries]

/-- Exchange the two pairs, apply the left dual, then restore their order. -/
def rightDual (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (F : Tensor V 0 4) : Tensor V 0 4 :=
  permute flipPairs (leftDual L o (permute flipPairs F))

theorem entries_flipPairs (b : Basis Slot ℝ V) (F : Tensor V 0 4) (a c d e : Slot) :
    entries b (permute flipPairs F) a c d e = entries b F d e a c := by
  rw [entries_permute]; rfl

theorem entries_rightDual (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (F : Tensor V 0 4) (a c d e : Slot) :
    entries b (rightDual L o F) a c d e =
      (1/2 : ℝ) * ∑ i, ∑ j, WeylArray.sign i * WeylArray.sign j *
        WeylArray.epsilon4 d e i j * entries b F a c i j := by
  rw [rightDual,entries_flipPairs,entries_leftDual hb ho,WeylArray.leftDual_apply]
  simp only [entries_flipPairs]

theorem IsWeyl.magnetic_frame (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (i j : Spatial) :
    magnetic L o (b 0) F ![spatialVector hb i,spatialVector hb j] =
      WeylArray.H (Bel.entries b F) i j := by
  rw [Bel.magnetic_frame,entries_leftDual hb ho,(h.entries hb).dual_blocks.1]

theorem IsWeyl.dual (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) : IsWeyl L (leftDual L o F) := by
  rw [isWeyl_iff hb,entries_leftDual hb ho]
  exact (h.entries hb).dual

theorem IsWeyl.dual_dual (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) : leftDual L o (leftDual L o F) = -F := by
  apply entries_injective b
  rw [entries_leftDual hb ho,entries_leftDual hb ho,entries_neg]
  exact (h.entries hb).dual_dual

theorem IsWeyl.dual_magnetic (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (i j : Spatial) :
    magnetic L o (b 0) (leftDual L o F) ![spatialVector hb i,spatialVector hb j] =
      -electric L (b 0) F ![spatialVector hb i,spatialVector hb j] := by
  rw [(h.dual hb ho).magnetic_frame hb ho,entries_leftDual hb ho,
    (h.entries hb).dual_blocks.2,electric_frame]
  rfl

theorem IsWeyl.dual_eq_right (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) : leftDual L o F = rightDual L o F := by
  refine entries_ext b fun a c d e => ?_
  rw [entries_leftDual hb ho,entries_rightDual hb ho]
  exact (h.entries hb).rightDual a c d e

end Fibre

section Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : DivCurl.TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4}

theorem TFrame.observer_four (h : TFrame o w T b) (hg : IsLorentzian I g)
    (F : Tensor (TangentSpace I p) 0 4) :
    hg.observerNorm h.future.2 F ^ 2 = WeylArray.lengthSq (entries b F) := by
  letI := tangent_finite I p
  rw [hg.observerNorm_sq, hg.observerSquared_covariant h.future.2 b, ← h.head,
    DivCurl.observer_contract_eq h.frame,DivCurl.spacetimeNorm_sq]
  simp only [WeylArray.lengthSq,entries_apply,value]

theorem TFrame.observer_three (h : TFrame o w T b) (hg : IsLorentzian I g)
    (F : Tensor (TangentSpace I p) 0 3) :
    hg.observerNorm h.future.2 F ^ 2 =
      ∑ i, ∑ j, ∑ k, components b 0 3 F (Fin.elim0,![i,j,k]) ^ 2 := by
  rw [h.observer hg,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [show Fin.cons i (Fin.cons j (Fin.cons k (Fin.elim0 : Fin 0 → Slot))) =
    (![i,j,k] : Fin 3 → Slot) by funext l; fin_cases l <;> rfl]

/-- Observer lengths count all ordered components, hence the factor eight. -/
theorem TFrame.reconstruction (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F) :
    letI := tangent_finite I p
    let A := WeylArray.E (entries b F)
    let D := WeylArray.E (entries b (leftDual (hg.flat p) w F))
    A.IsSymm ∧ D.IsSymm ∧ A.trace = 0 ∧ D.trace = 0 ∧
    entries b F = WeylArray.W A D ∧
    hg.observerNorm h.future.2 F ^ 2 = 8 * (DivCurl.blockNorm A ^ 2 + DivCurl.blockNorm D ^ 2) ∧
    hg.observerNorm h.future.2 (leftDual (hg.flat p) w F) = hg.observerNorm h.future.2 F := by
  letI := tangent_finite I p
  have hb : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := h.frame
  have ha := IsWeyl.entries hF hb
  obtain ⟨he,hA,hD,ht,hu⟩ := ha.decomposition
  dsimp only
  rw [entries_leftDual hb h.positive,ha.dual_blocks.1]
  refine ⟨hA,hD,ht,hu,he,?_,?_⟩
  · rw [h.observer_four,ha.length_sq,DivCurl.blockNorm_sq,DivCurl.blockNorm_sq]
    rfl
  · have hh := h.observer_four hg (leftDual (hg.flat p) w F)
    rw [entries_leftDual hb h.positive,ha.dual_length_sq,← h.observer_four hg] at hh
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hh

end Observer
end Curvature.Bel
