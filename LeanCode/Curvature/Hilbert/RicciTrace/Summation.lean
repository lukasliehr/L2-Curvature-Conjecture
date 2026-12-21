import Curvature.Hilbert.RicciTrace.Algebra
import Curvature.Hilbert.RicciTrace.Jets
import Curvature.Introduction.Size.Norm

/-!
# Summing over the differentiation slots

Split off each outermost derivative with the same basis on both
sides of the comparison. The only dimension factor is in the
four-versus-two slot calculation at the end of each word.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature
open Tensor
open Harmonic (X)
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open DivCurl.Recovery.Commute
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {p : M}

namespace Hilbert.RicciTrace

theorem tuples_four (f : (Fin 4 → Spatial) → ℝ) :
    (∑ J, f J) = ∑ i, ∑ j, ∑ k, ∑ l, f ![i,j,k,l] := by
  simp only [sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg f ?_
  funext b
  fin_cases b <;> rfl

theorem tuples_two (f : (Fin 2 → Spatial) → ℝ) :
    (∑ J, f J) = ∑ i, ∑ j, f ![i,j] := by
  simp only [sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg f ?_
  funext b
  fin_cases b <;> rfl

theorem word_bound (e : Frame hg p) (L : List Spatial) :
    (∑ J, jet hg (curvature_regular hg) J L ⟨p,e.val⟩ ^ 2) ≤
      4 * (∑ J, jet hg (ricci_regular hg) J L ⟨p,e.val⟩ ^ 2) := by
  rw [tuples_four,tuples_two]
  exact (square (skew hg L ⟨p,e.val⟩) (ricci hg L ⟨p,e.val⟩) (contracted hg L e)).trans_le
    (sub_le_self _ (sq_nonneg _))

theorem prefix_sum {r s : ℕ} (a : ℕ)
    (F : ∀ t : ℕ, (Fin (r+t) → Spatial) → ℝ)
    (G : ∀ t : ℕ, (Fin (s+t) → Spatial) → ℝ)
    (h : ∀ L : List Spatial, (∑ J, F L.length (extend L J)) ≤
      4 * ∑ J, G L.length (extend L J)) :
    (∑ J, F a J) ≤ 4 * ∑ J, G a J := by
  induction a generalizing F G with
  | zero => exact h []
  | succ a ih =>
    refine (sum_tuples_succ (n := r+a) (F (a+1))).trans_le ?_
    refine le_trans ?_ (le_of_eq (congrArg (fun z : ℝ => 4*z)
      (sum_tuples_succ (n := s+a) (G (a+1))).symm))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      ih (fun n J => F (n+1) (Fin.cons i J)) (fun n J => G (n+1) (Fin.cons i J))
        (fun L => h (i::L))

theorem tensor_bound (a : ℕ) (p : M) :
    hg.tensorNorm (hg.jetTensor a p) ^ 2 ≤ 4 * hg.tensorNorm (hg.ricciJetTensor a p) ^ 2 := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [Harmonic.X]) p
  rw [← hg.covJets_curvature,← hg.covJets_ricci,hg.covariant_square_ortho e.val e.property,
    hg.covariant_square_ortho e.val e.property]
  exact prefix_sum (r := 4) (s := 2) a
    (fun n J => entry (hg.covJets (curvature_regular hg).coarea n) Fin.elim0 J ⟨p,e.val⟩ ^ 2)
    (fun n J => entry (hg.covJets (ricci_regular hg).coarea n) Fin.elim0 J ⟨p,e.val⟩ ^ 2)
    (word_bound hg e)

end Hilbert.RicciTrace
end Curvature
