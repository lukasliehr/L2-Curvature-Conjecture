import Curvature.Bel.Algebra.Symmetry

/-!
# Exact energy and symmetry of the polarized tensor

Theorem 19.12 (`sc:bel:algebra`), parts (i), (iii) and (iv).
Both Weyl inputs live on the same fibre with the same metric and
orientation. The observer length counts all ordered components.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.WeylArray

theorem IsWeyl.neg {A : Components} (h : IsWeyl A) : IsWeyl (-A) where
  first i j k l := by simp only [Pi.neg_apply,h.first i j k l]
  second i j k l := by simp only [Pi.neg_apply,h.second i j k l]
  exchange i j k l := by simp only [Pi.neg_apply,h.exchange i j k l]
  cyclic i j k l := by simp only [Pi.neg_apply,← neg_add,h.cyclic,neg_zero]
  trace j l := by
    have hh := h.trace j l
    simp only [ricci,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_eq_zero]
    exact hh

end Curvature.WeylArray

namespace Curvature.Bel

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F G : Tensor V 0 4}

theorem IsWeyl.add (h : IsWeyl L F) (k : IsWeyl L G)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) : IsWeyl L (F + G) := by
  rw [isWeyl_iff hb,entries_add]
  exact (h.entries hb).add (k.entries hb)

theorem IsWeyl.sub (h : IsWeyl L F) (k : IsWeyl L G)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) : IsWeyl L (F - G) := by
  rw [isWeyl_iff hb,sub_eq_add_neg,entries_add,entries_neg]
  exact (h.entries hb).add (k.entries hb).neg

theorem polar_symmetric (h : IsWeyl L F) (k : IsWeyl L G)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (o : Orientation ℝ V Slot) :
    TotallySymmetric (polar L o F G) := by
  intro σ v
  rw [polar_identity]
  simp only [map_smul,map_sub,smul_apply,sub_apply,Q_symmetric (h.add k hb) hb o σ v,
    Q_symmetric (h.sub k hb) hb o σ v]

end Fibre

section Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : DivCurl.TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4}

theorem TFrame.energy_density (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F) :
    letI := tangent_finite I p
    let A := WeylArray.E (entries b F)
    let D := WeylArray.E (entries b (leftDual (hg.flat p) w F))
    value (Q (hg.flat p) w F) T T T T = energy A D ∧
      energy A D = 1/8 * hg.observerNorm h.future.2 F ^ 2 := by
  letI := tangent_finite I p
  have hb : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := h.frame
  refine ⟨?_,?_⟩
  · have ht := (Q_components hF hb h.positive).1
    rwa [entries_apply,h.head] at ht
  · have he := (h.reconstruction hg hF).2.2.2.2.2.1
    rw [he,DivCurl.blockNorm_sq,DivCurl.blockNorm_sq]
    unfold energy WeylArray.blockLengthSq
    ring

/-- This version requires no prior choice of observer frame. -/
theorem FutureUnit.energy_density (h : FutureUnit o T) (hg : IsLorentzian I g)
    (hd : finrank ℝ E = 4) (w : Orientation ℝ (TangentSpace I p) Slot)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F) :
    letI := tangent_finite I p
    value (Q (hg.flat p) w F) T T T T = 1/8 * hg.observerNorm h.2 F ^ 2 := by
  obtain ⟨_,hb⟩ := h.exists_frame hg hd w
  exact (hb.energy_density hg hF).1.trans (hb.energy_density hg hF).2

end Observer
end Curvature.Bel
