import Curvature.Bel.Conventions

/-!
# Vacuum curvature is a Weyl field

Lemma 19.5 (`st:bel:vacuum-weyl`). The cyclic identity uses the first
Bianchi identity in the curvature convention of Section 10. The
contraction is on the first and third slots, with the time sign.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

section Point

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    (hg : IsLorentzian I g) {p : M}

theorem four_cyclic (x y z w : TangentSpace I p) :
    hg.four p x y z w + hg.four p y z x w + hg.four p z x y w = 0 := by
  rw [hg.four_swap_last x y z w,hg.four_swap_last y z x w,hg.four_swap_last z x y w,
    hg.lower_mixed,hg.lower_mixed,hg.lower_mixed,← neg_add,← neg_add,
    ← add_apply,← add_apply,← map_add,← map_add,hg.first_bianchi,map_zero,zero_apply,neg_zero]

theorem vacuum_entries {b : Basis Slot ℝ (TangentSpace I p)}
    (hb : Observer.LorentzFrame (g p).toBilinForm b 0) (hv : hg.ricciJet 0 p = 0) :
    WeylArray.IsWeyl (fun i j k l => hg.four p (b i) (b j) (b k) (b l)) := by
  have h : PairSymm (fun i j k l : Slot => hg.four p (b i) (b j) (b k) (b l)) :=
    ⟨⟨fun _ _ _ _ => hg.four_swap_first _ _ _ _, fun _ _ _ _ => hg.four_swap_last _ _ _ _⟩,
      fun _ _ _ _ => hg.pair_symmetry _ _ _ _⟩
  refine ⟨h,fun i j k l => (cyclic_reorder h i j k l).symm.trans (four_cyclic hg _ _ _ _),?_⟩
  intro j l
  have ht := (hg.signed_traces (b := b) (ε := WeylArray.sign)
    (fun i => (sq _).symm.trans (WeylArray.sign_sq i)) hb).1 (b j) (b l)
  exact ht.symm.trans (by rw [SmoothMetric.ricciValue,hv]; rfl)

end Point

local notation "I" => 𝓘(ℝ, Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] {g : BilinearField I M}

/-- The smooth geometric curvature field itself, on the given open set. -/
theorem vacuum_weyl (hg : IsLorentzian I g) {U : Set M} (hU : IsOpen U) (hv : hg.VacuumOn U) :
    IsWeylFieldOn hg hg.curvatureTensor U := by
  refine ⟨hU, ?_, ?_⟩
  · intro χ hχ A B
    exact (hg.smooth_curvatureTensor basis χ hχ A B).mono (by simp)
  intro p hp
  letI := tangent_finite I p
  obtain ⟨b,hb⟩ := lorentz_frame hg (by simp [Model,Slot]) p
  have he : entries b (hg.curvatureTensor p) =
      fun i j k l => hg.four p (b i) (b j) (b k) (b l) := by
    funext i j k l
    rw [entries,Tensor.components_eq_evaluate,hg.curvatureTensor_apply]
    rfl
  apply isWeyl_of_entries (L := hg.flat p) (b := b) hb
  rw [he]
  exact vacuum_entries hg hb (hv p hp)

end Curvature.Bel
