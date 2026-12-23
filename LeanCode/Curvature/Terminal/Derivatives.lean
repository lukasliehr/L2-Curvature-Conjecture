import Curvature.Terminal.Setting.Norms

/-!
# Sobolev norms of classical derivatives

For the lemmas `st:terminal-all:comparability` and `st:terminal-all:interpolation`. The classical
partials commute, so adding the multi-index of a word is an injection of the multi-indices. A
derivative of order a is therefore bounded in `H^s` by the function in `H^{s+a}`, with constant one.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal

open Sobolev (axis coordinateDirections directional directional_contDiffOn directional_perm)
open Weighted (Index JetIndex LocalSobolev MemSobolev Region StringIndex X degree derivative
  directions multiplicity unweightedNorm unweightedSq vol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {Ω : Region}
    {α β : Index} {L : List X} {n s a : ℕ}

theorem directional_append (L L' : List X) (f : X → E) :
    directional (L ++ L') f = directional L (directional L' f) := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [List.cons_append,directional,ih]

theorem coordinate_perm (α β : Index) :
    (coordinateDirections α ++ coordinateDirections β).Perm (coordinateDirections (α + β)) := by
  unfold coordinateDirections
  refine (List.flatMap_append_perm _ _ _).trans ?_
  simp only [Pi.add_apply,List.replicate_add]
  exact .refl _

theorem degree_add (α β : Index) : degree (α + β) = degree α + degree β :=
  Finset.sum_add_distrib

theorem coordinate_length (α : Index) : (coordinateDirections α).length = degree α := by
  simp [degree]

variable [CompleteSpace E]

/-- The weak derivative of a classical derivative. The list L is any order of the directions. -/
theorem derivative_directional (hf : ContDiffOn ℝ n f Ω) (hL : L.Perm (coordinateDirections β))
    (h : degree α + degree β ≤ n) :
    derivative Ω α (directional L f) =ᵐ[vol Ω] derivative Ω (α + β) f := by
  have hl : L.length = degree β := hL.length_eq.trans (coordinate_length β)
  have h₁ := Weighted.derivative_classical (s := degree α) (α := α)
    (directional_contDiffOn (k := degree α) (vs := L) Ω.isOpen hf (by rwa [hl])) le_rfl
  have h₂ := Weighted.derivative_classical (α := α + β) hf (by rwa [degree_add])
  rw [Mixed.derivs_axis] at h₁ h₂
  refine h₁.trans (EventuallyEq.trans ?_ h₂.symm)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [← directional_append]
  exact directional_perm Ω.isOpen hf (by rwa [List.length_append,coordinate_length,hl])
    ((List.Perm.append_left _ hL).trans (coordinate_perm α β)) hx

/-- A classical derivative of order `|β|` is bounded in `H^s` by the function in `H^{s+|β|}`. -/
theorem directional_norm_le (hf : ContDiffOn ℝ n f Ω) (hL : L.Perm (coordinateDirections β))
    (h : s + degree β ≤ n) :
    unweightedNorm Ω s (directional L f) ≤ unweightedNorm Ω (s + degree β) f := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedNorm_sq]
  let φ : JetIndex s ↪ JetIndex (s + degree β) :=
    ⟨fun α => ⟨α.val + β,Weighted.mem_indices.mpr (by
      rw [degree_add]
      exact Nat.add_le_add_right (Weighted.mem_indices.mp α.property) _)⟩,
      fun α γ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))⟩
  refine Eq.trans_le ?_ ((Finset.sum_map Finset.univ φ fun γ =>
    eLpNorm (derivative Ω γ.val f) 2 (vol Ω) ^ 2).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_congr_ae (derivative_directional hf hL
    ((Nat.add_le_add_right (Weighted.mem_indices.mp α.property) _).trans h))]
  rfl

/-- The same bound for the derivative along an ordered word of length a. -/
theorem word_norm_le (hf : ContDiffOn ℝ n f Ω) (σ : StringIndex a) (h : s + a ≤ n) :
    unweightedNorm Ω s (directional (directions σ) f) ≤ unweightedNorm Ω (s + a) f := by
  have hd := Weighted.degree_multiplicity σ
  have hb := directional_norm_le (s := s) hf (Weighted.directions_perm σ) (by rwa [hd])
  rwa [hd] at hb

theorem directions_single (l : Fin 3) : directions ![l] = [axis l] := by
  simp [directions,axis]

/-- A first partial derivative is bounded in `H^s` by the function in `H^{s+1}`. -/
theorem partial_norm_le (hf : ContDiffOn ℝ n f Ω) (l : Fin 3) (h : s + 1 ≤ n) :
    unweightedNorm Ω s (fun x => fderiv ℝ f x (axis l)) ≤ unweightedNorm Ω (s + 1) f := by
  have hb := word_norm_le hf ![l] h
  rwa [directions_single] at hb

/-- The Sobolev size depends on the values in Ω only. -/
theorem size_congr {f f' : X → E} (hf : LocalSobolev Ω s f) (he : ∀ x ∈ Ω, f x = f' x) :
    unweightedNorm Ω s f = unweightedNorm Ω s f' := by
  have h : f =ᵐ[vol Ω] f' := (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => he x hx
  unfold unweightedNorm unweightedSq
  exact congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2)
    (eLpNorm_congr_ae (hf.derivative_congr h α)))

end Curvature.Terminal
