import Curvature.Initial.InverseJets.Recurrence
import Curvature.Analysis.MixedProduct.Open

/-!
# Cartesian and parameter multi-indices

For `st:fd057-1:inverse-jets`, put the Cartesian derivatives first
in the word of directions, with the parameter derivatives on the
inside. The ordered proof bounds every interleaving as well.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.InverseJets
open Sobolev (MultiIndex directional)
open Mixed (word derivs)
open Parabolic.Graph (Plane Ambient)

def xAxis (i : Fin 3) : Source := direction (.inl i)
def parameterAxis (i : Fin 2) : Source := direction (.inr i)

def mixedWord (β : MultiIndex 3) (α : MultiIndex 2) : List Letter :=
  (word β).map Sum.inl ++ (word α).map Sum.inr

private theorem length_word {d : ℕ} (a : MultiIndex d) : (word a).length = ∑ i, a i := by
  simp only [word,List.length_flatMap,List.length_replicate,
    ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem length_mixed (β : MultiIndex 3) (α : MultiIndex 2) :
    (mixedWord β α).length = (∑ i, β i) + ∑ j, α j := by
  simp [mixedWord,length_word]

theorem weight_mixed (β : MultiIndex 3) (α : MultiIndex 2) :
    weight (mixedWord β α).get = ∑ j, α j := by
  let l := mixedWord β α
  have he : weight l.get = (l.map param).sum := by
    change (∑ i, param (l.get i)) = _
    rw [← Fin.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map param) (List.ofFn_get l).symm).trans
      List.map_ofFn).symm
  have hl (u : List (Fin 3)) : ((u.map (Sum.inl : Fin 3 → Letter)).map param).sum = 0 := by
    induction u with
    | nil => rfl
    | cons i u ih => simp only [List.map_cons,List.sum_cons,param,ih,zero_add]
  have hr (u : List (Fin 2)) : ((u.map (Sum.inr : Fin 2 → Letter)).map param).sum = u.length := by
    induction u with
    | nil => rfl
    | cons i u ih => simp only [List.map_cons,List.sum_cons,param,ih,List.length_cons,Nat.add_comm]
  exact he.trans (by unfold l mixedWord; rw [List.map_append,List.sum_append,hl,hr,length_word,zero_add])

private theorem append (v w : List Source) (R : Source → ℝ) :
    directional (v ++ w) R = directional v (directional w R) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append,directional,ih]

theorem mixed_eq {Ω : Set Source} {R : Source → ℝ} {x : Source}
    (ho : IsOpen Ω) (hR : ContDiffOn ℝ ∞ R Ω) (hx : x ∈ Ω)
    (β : MultiIndex 3) (α : MultiIndex 2) :
    derivs xAxis β (derivs parameterAxis α R) x = jet R x (mixedWord β α).get := by
  let w := mixedWord β α
  have hd : ContDiffOn ℝ w.length R Ω :=
    hR.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he := Sobolev.directional_eq_iteratedFDeriv ho hd le_rfl (direction ∘ w.get) hx
  rw [← List.map_ofFn,List.ofFn_get] at he
  unfold w mixedWord at he
  rw [List.map_append,List.map_map,List.map_map,append] at he
  exact he

theorem Data.mixed {j : ℕ} {M L c ε : ℝ} {x : Source} {G : Source → Ambient} {R : Source → ℝ}
    {r : Target → ℝ} (h : Data (j+2) M L c ε x G R r) {Ω : Set Source}
    (ho : IsOpen Ω) (hR : ContDiffOn ℝ ∞ R Ω) (hx : x ∈ Ω)
    {β : MultiIndex 3} {α : MultiIndex 2} (hb : ∑ i, β i ≤ j) (ha : ∑ i, α i ≤ 2) :
    |derivs xAxis β (derivs parameterAxis α R) x| ≤ constant M L c (j+2) * ε := by
  rw [mixed_eq ho hR hx]
  exact h.bound le_rfl _ (by rw [length_mixed]; omega) _ ((weight_mixed β α).trans_le ha)

end Curvature.Initial.InverseJets
