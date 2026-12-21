import Curvature.DivCurl.Recovery.Current.Field
import Curvature.Introduction.Size

/-!
# A single free slot in a metric pairing

Lemma `st:remainder-flux:initial-hierarchy`. Pair a covariant
d-tensor with the final d slots of a covariant (d+1)-tensor.
The first slot of the latter is free and then raised. This
description applies to every d, including zero.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.InitialHierarchy

open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open DivCurl.Recovery.Current (traces_add traces_ortho regular_traces covAlong_traces)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

variable {d : ℕ}

private def places (d : ℕ) : Fin (d+(d+1)) → Fin (pairedRank d 1) :=
  Fin.append (left 1) (Fin.cons (free d 0) (right 1))

private theorem places_surj (d : ℕ) : Function.Surjective (places d) := by
  intro i
  obtain ⟨j,rfl⟩ := (positions d 1).surjective i
  rcases j with j | j | j
  · exact ⟨Fin.castAdd (d+1) j,by change _ = left 1 j; simp [places]⟩
  · exact ⟨Fin.natAdd d j.succ,by change _ = right 1 j; simp [places]⟩
  · rw [Subsingleton.elim j 0]
    exact ⟨Fin.natAdd d 0,by change _ = free d (0 : Fin 1); simp [places]⟩

def reorder (d : ℕ) : Fin (pairedRank d 1) ≃ Fin (d+(d+1)) :=
  (Equiv.ofBijective (places d) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨places_surj d,by simp only [Fintype.card_fin,pairedRank]; omega⟩)).symm

private theorem labels (i : Spatial) (J : Fin d → Spatial) :
    fill ![i] d (fun a => (J a,J a)) ∘ (reorder d).symm =
      Fin.append J (Fin.cons i J) := by
  change _ ∘ places d = _
  funext a
  induction a using Fin.addCases with
  | left l => simp [places,fill_left]
  | right l =>
    cases l using Fin.cases with
    | zero => simp [places,fill_free]
    | succ l => simp [places,fill_right]

section Vector

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V)

def combine (A : Tensor V 0 (d+(d+1))) : Tensor V 1 0 :=
  (lower L 0 0).symm (traces L 1 d (permute (reorder d) A))

theorem combine_add (A B : Tensor V 0 (d+(d+1))) :
    combine L (A+B) = combine L A + combine L B := by
  have he : permute (reorder d) (A+B) = permute (reorder d) A + permute (reorder d) B := by
    apply (components (finBasis ℝ V) _ _).injective
    funext ⟨i,j⟩
    rw [Subsingleton.elim i Fin.elim0]
    simp only [map_add,Pi.add_apply,permute_components]
  rw [combine,he,traces_add,map_add]
  rfl

theorem combine_components (hs : ∀ u v, L u v = L v u) (e : Basis Spatial ℝ V)
    (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)
    (A : Tensor V 0 d) (B : Tensor V 0 (d+1)) (i : Spatial) :
    components e 1 0 (combine L (product A B)) (![i],Fin.elim0) =
      ∑ J, components e 0 d A (Fin.elim0,J) * components e 0 _ B (Fin.elim0,Fin.cons i J) := by
  have h := DivCurl.raise_ortho L hs e he (0 : Fin 1) (0 : Fin 1)
    (traces L 1 d (permute (reorder d) (product A B))) Fin.elim0 Fin.elim0 i
  have hi : Fin.insertNth (α := fun _ : Fin 1 => Spatial) 0 i Fin.elim0 = ![i] := by
    funext j
    fin_cases j
    rfl
  rw [hi,traces_ortho L hs e he] at h
  refine h.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [permute_components,labels]
  have hel : (Fin.elim0 : Fin (0+0) → Spatial) =
      Fin.append (Fin.elim0 : Fin 0 → Spatial) (Fin.elim0 : Fin 0 → Spatial) :=
    Subsingleton.elim _ _
  rw [hel,product_components e A B,← hel]

end Vector
end Curvature.Sequence.InitialHierarchy
