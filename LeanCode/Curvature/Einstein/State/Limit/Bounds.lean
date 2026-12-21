import Curvature.Einstein.State.Calculus
import Curvature.Wave.EnergyFamily.Basic

/-!
# Size of continuous all-order paths

For `st:fd029-3:iteration-bounds` and `st:fd029-3:iteration-limit`,
the multi-index square sum is continuous on each compact interval.
Compare differences using the actual Fourier lifts of both inputs,
even if the available time regularities are different.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

variable {V : Type*} [NormedAddCommGroup V] {I : Set ℝ} {k l : ℕ∞}
    {u v : Field V} {t C : ℝ} {m n : ℕ}

section Size

variable [NormedSpace ℝ V]

theorem size_nonneg (m : ℕ) (u : Domain → V) : 0 ≤ size m u := ENNReal.toReal_nonneg

theorem pathSize_le (hi : I.Nonempty) (h : ∀ t ∈ I, size m (u t) ≤ C) :
    pathSize I m u ≤ C :=
  csSup_le (hi.image _) (by rintro _ ⟨t,ht,rfl⟩; exact h t ht)

theorem pathSize_nonneg (hi : I.Nonempty) (m : ℕ) (u : Field V) : 0 ≤ pathSize I m u := by
  obtain ⟨t,ht⟩ := hi
  exact Real.sSup_nonneg' ⟨_,mem_image_of_mem _ ht,size_nonneg _ _⟩

end Size

namespace Curve
open Sobolev (Hs indices)

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hu : Curve I k u)

include hu in
theorem size_le_pathSize (hc : IsCompact I) (m : ℕ) (ht : t ∈ I) :
    size m (u t) ≤ pathSize I m u := by
  exact le_csSup (hc.image_of_continuousOn (hu.size_continuous m)).bddAbove (mem_image_of_mem _ ht)

include hu in
theorem pathSize_attained (hc : IsCompact I) (hi : I.Nonempty) (m : ℕ) :
    ∃ t ∈ I, size m (u t) = pathSize I m u :=
  (hc.image_of_continuousOn (hu.size_continuous m)).sSup_mem (hi.image _)

include hu in
theorem pathSize_mono (hc : IsCompact I) (hi : I.Nonempty) (hmn : m ≤ n) :
    pathSize I m u ≤ pathSize I n u :=
  pathSize_le hi fun _ ht => (hu.size_mono hmn ht).trans (hu.size_le_pathSize hc n ht)

theorem atOrder_eq (hu' : Curve I l u) (m : ℕ) (ht : t ∈ I) :
    hu.atOrder m t = hu'.atOrder m t :=
  hu'.unique m ht _ (hu.represents m ht)

theorem atOrder_sub (hv : Curve I k v) (m : ℕ) (ht : t ∈ I) :
    (hu.sub hv).atOrder m t = hu.atOrder m t - hv.atOrder m t := by
  symm
  apply (hu.sub hv).unique m ht
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans ((hu.represents m ht).sub (hv.represents m ht))

theorem size_sub_comparison (hv : Curve I l v) (m : ℕ) (ht : t ∈ I) :
    size m ((u-v) t) ≤ ‖hu.atOrder m t - hv.atOrder m t‖ ∧
      ‖hu.atOrder m t - hv.atOrder m t‖ ≤ 2^m * size m ((u-v) t) := by
  have ha := hu.of_le (bot_le : (⊥ : ℕ∞) ≤ k)
  have hb := hv.of_le (bot_le : (⊥ : ℕ∞) ≤ l)
  have he := (ha.sub hb).size_comparison m ht
  rw [ha.atOrder_sub hb m ht,ha.atOrder_eq hu m ht,hb.atOrder_eq hv m ht] at he
  exact he

theorem size_eq_familyNorm (m : ℕ) (ht : t ∈ I) :
    size m (u t) = Wave.familyNorm (indices 3 m) (fun α => Graph.part m α (hu.atOrder m t)) := by
  apply (sq_eq_sq₀ (size_nonneg _ _) (Wave.familyNorm_nonneg _ _)).mp
  rw [Wave.familyNorm_sq,hu.size_sq m ht]

private theorem family_sub_le {W ι : Type*} [NormedAddCommGroup W] (S : Finset ι) (a b : ι → W) :
    Wave.familyNorm S (fun i => a i - b i) ≤ Wave.familyNorm S a + Wave.familyNorm S b := by
  simpa only [sub_eq_add_neg,Wave.familyNorm,norm_neg] using
    (Wave.familyNorm_add_le S a (fun i => -b i))

include hu in
theorem size_sub_le (hv : Curve I k v) (m : ℕ) (ht : t ∈ I) :
    size m ((u-v) t) ≤ size m (u t) + size m (v t) := by
  rw [(hu.sub hv).size_eq_familyNorm m ht,hu.atOrder_sub hv m ht,
    hu.size_eq_familyNorm m ht,hv.size_eq_familyNorm m ht]
  simp only [map_sub]
  exact family_sub_le _ (fun α => Graph.part m α (hu.atOrder m t))
    (fun α => Graph.part m α (hv.atOrder m t))

include hu in
theorem pathSize_sub_le (hv : Curve I k v) (hc : IsCompact I) (hi : I.Nonempty) (m : ℕ) :
    pathSize I m (u-v) ≤ pathSize I m u + pathSize I m v :=
  pathSize_le hi fun _ ht => (hu.size_sub_le hv m ht).trans
    (add_le_add (hu.size_le_pathSize hc m ht) (hv.size_le_pathSize hc m ht))

end Curve
end Curvature.Einstein.Iteration
