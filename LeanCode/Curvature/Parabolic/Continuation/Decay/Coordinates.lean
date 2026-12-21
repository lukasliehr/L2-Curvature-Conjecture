import Curvature.Parabolic.Continuation.Decay.Basic

/-!
# Reduction to mixed coordinate derivatives

The ordered ambient evaluations of a jet agree with the corresponding
multi-index partials on the interior. Continuity extends this identity
to both time faces. Expanding in a basis then bounds any fixed list
of directions using only the coordinate bounds of Lemma 21.15.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Decay
open Pointwise (Point strip)
open Sobolev (MultiIndex multiplicity directional directional_eq_iteratedFDeriv directional_perm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {P : Set E} {r : Point E → ℝ} {n k : ℕ}

theorem coordinate_jet (hab : a < b) (ho : IsOpen P)
    (hs : ContDiffOn ℝ ∞ r (strip a b P)) (e : Fin k → Point E) (j : Fin n → Fin k) :
    EqOn (jet a b P r (e ∘ j))
      (Mixed.derivsWithin e (multiplicity (List.ofFn j)) r (strip a b P)) (strip a b P) := by
  let S := strip a b P
  let α := multiplicity (List.ofFn j)
  have hu := unique hab ho
  have hf : ContDiffOn ℝ n r S := hs.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have hp : (List.ofFn j).Perm (Mixed.word α) := by
    refine List.perm_iff_count.mpr fun i => ?_
    change α i = multiplicity (Mixed.word α) i
    rw [Mixed.multiplicity_word]
  have he : EqOn (jet a b P r (e ∘ j)) (Mixed.derivsWithin e α r S) (interior S) := by
    intro x hx
    have hh := directional_eq_iteratedFDeriv isOpen_interior (hf.mono interior_subset)
      le_rfl (e ∘ j) hx
    rw [← List.map_ofFn] at hh
    dsimp only at hh
    unfold jet
    rw [Mixed.derivsWithin_eq e α hu hs hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.contDiffAt (mem_interior_iff_mem_nhds.mp hx))
        (interior_subset hx),← hh]
    exact directional_perm isOpen_interior (hf.mono interior_subset) (by simp) (hp.map e) hx
  have hl : ContinuousOn (jet a b P r (e ∘ j)) S :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ (e ∘ j)).continuous.comp_continuousOn
      (hf.continuousOn_iteratedFDerivWithin le_rfl hu)
  have hr := Mixed.continuousOn_derivsWithin e α hu hs
  intro x hx
  have hd : x ∈ closure (interior S) := by
    unfold S strip
    rw [interior_prod_eq,interior_prod_eq,ho.interior_eq,interior_Icc,interior_univ,
      closure_prod_eq,closure_prod_eq,closure_Ioo hab.ne,closure_univ]
    exact ⟨subset_closure hx.1,hx.2⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hd
  exact tendsto_nhds_unique_of_eventuallyEq ((hl x hx).mono interior_subset)
    ((hr x hx).mono interior_subset) (he.eventuallyEq.filter_mono inf_le_right)

theorem bounded_of_coordinates (hab : a < b) (ho : IsOpen P)
    (hs : ContDiffOn ℝ ∞ r (strip a b P)) (e : Module.Basis (Fin k) ℝ (Point E))
    (hb : ∀ K : Set E, IsCompact K → K ⊆ P → ∀ α : MultiIndex k,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ strip a b K,
        ‖Mixed.derivsWithin e α r (strip a b P) x‖ ≤ C) :
    Bounded a b P r := by
  intro K hk hK n v
  choose C hC hc using hb K hk hK
  let w (j : Fin n → Fin k) := ∏ i, e.repr (v i) (j i)
  let α (j : Fin n → Fin k) := multiplicity (List.ofFn j)
  refine ⟨∑ j, ‖w j‖ * C (α j),Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (hC _),fun x hx => ?_⟩
  let T := iteratedFDerivWithin ℝ n r (strip a b P) x
  have he : T v = ∑ j : Fin n → Fin k, w j • T (e ∘ j) := by
    calc
      _ = T.toMultilinearMap (fun i => ∑ j, e.repr (v i) j • e j) := by
        simp_rw [e.sum_repr]
        rfl
      _ = _ := by
        rw [T.toMultilinearMap.map_sum (fun (i : Fin n) (j : Fin k) => e.repr (v i) j • e j)]
        exact Finset.sum_congr rfl fun j _ =>
          T.toMultilinearMap.map_smul_univ (fun i => e.repr (v i) (j i)) (e ∘ j)
  change ‖T v‖ ≤ _
  rw [he]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change ‖jet a b P r (e ∘ j) x‖ ≤ _
  rw [coordinate_jet hab ho hs e j (show x ∈ strip a b P from ⟨hK hx.1,hx.2⟩)]
  exact hc (α j) x hx

end Curvature.Parabolic.Continuation.Decay
