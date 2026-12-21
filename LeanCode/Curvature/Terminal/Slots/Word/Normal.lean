import Curvature.Terminal.Slots.Word.Exchange

/-!
# The innermost curvature derivative

For `init:slots` remove a normal from the innermost derivative by
the differentiated vacuum divergence or the differential Bianchi
identity. Each resulting term has a spatial derivative. Move that
letter to the front, applying the lower-order product formula at
each interchange. This avoids induction on the number of normals.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open Registration.Prefix.Commute (Word Jet block inverse entries opposite pick pre action distribute)
open DivCurl.MaximalVacuum (slotEmbedding)
open Registration.Prefix

theorem trace_zero (z : State) (A : Word) (i c d : Slot) :
    z.jet (A ++ [0,0,i,c,d]) =
      ∑ a : Spatial, z.jet (A ++ [a.succ,a.succ,i,c,d]) := by
  have ht := z.vacuum.divergence A i c d
  simp only [WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] at ht
  rw [Fin.sum_univ_succ] at ht
  simp only [WeylArray.sign_zero,WeylArray.sign_succ,neg_one_mul,one_mul] at ht
  linarith only [ht]

variable {q : ℕ} (h : Lower q) (A : Pattern) (hA : A.length = q)

include h hA

theorem normal_trace (i c d : Letter) :
    Captures (q+1) (A ++ [none,none,i,c,d]) := by
  let W := [i,c,d]
  obtain ⟨a,ha⟩ := fresh (names (A++W))
  have hh : Has inputs (q+3) (names (A ++ some a :: some a :: W))
      (observed (A ++ some a :: some a :: W)) :=
    spatial_anywhere h A (some a::W) a (by simp [W]) (by simp [W,hA]; omega)
  have he : (names (A ++ some a :: some a :: W)).Perm (a::a::names (A++W)) := by
    simp only [names_append,names_cons]
    exact (move_name _ _ _).trans ((move_name _ _ _).cons _)
  have ht := (hh.perm he).trace ha
  have ht' : names (A ++ [none,none,i,c,d]) = names (A++W) := by
    simp only [names_append,names_zero,W]
  unfold Captures
  rw [ht']
  refine ht.congr ?_
  intro z ρ
  simp only [names_append,List.mem_append,not_or] at ha
  simp only [observed,plug_append,plug_cons,plug_nil,mark,Function.update_self,
    plug_update ρ _ ha.1,plug_update ρ _ ha.2]
  exact (trace_zero _ _ _ _ _).symm

theorem normal_spatial (a b : ℕ) (c d : Letter) :
    Captures (q+1) (A ++ [none,some a,some b,c,d]) := by
  have h₁ := spatial_anywhere h A [none,some b,c,d] a (by simp) (by simp [hA]; omega)
  have h₂ := spatial_anywhere h A [none,some a,c,d] b (by simp) (by simp [hA]; omega)
  unfold Captures at *
  simp only [names_append,names_zero,names_cons] at h₁ h₂ ⊢
  have he := h₂.perm ((List.Perm.swap a b (names [c,d])).append_left (names A))
  refine (h₁.sub he).congr ?_
  intro z ρ
  simp only [observed,plug_append,plug_cons,plug_nil,mark]
  exact (z.val.vacuum.differential _ _ _ _ _ _).symm

theorem normal_last (i j c d : Letter) :
    Captures (q+1) (A ++ [none,i,j,c,d]) := by
  cases i with
  | none => exact normal_trace h A hA j c d
  | some i =>
    cases j with
    | some j => exact normal_spatial h A hA i j c d
    | none =>
      have hh := normal_trace h A hA (some i) c d
      unfold Captures at hh ⊢
      simp only [names_append,names_zero,names_cons] at hh ⊢
      refine hh.neg.congr ?_
      intro z ρ
      have he := (z.val.vacuum.pairs (plug ρ A ++ [0])).first (ρ i).succ 0 (mark ρ c) (mark ρ d)
      simpa only [block,List.append_assoc,List.singleton_append,observed,
        plug_append,plug_cons,plug_nil,mark] using he.symm

omit h hA in
private theorem split_last (W : Pattern) (hW : W.length = 4+(q+1)) :
    ∃ (A : Pattern) (x i j c d : Letter), A.length = q ∧ W = A ++ [x,i,j,c,d] := by
  have hh : (W.drop q).length = 5 := by rw [List.length_drop,hW]; omega
  have hu : ∃ f : Fin 5 → Letter, W.drop q = List.ofFn f := by
    rw [← List.ofFn_get (W.drop q)]
    exact ⟨_,List.ofFn_congr hh _⟩
  obtain ⟨f,hf⟩ := hu
  refine ⟨W.take q,f 0,f 1,f 2,f 3,f 4,by rw [List.length_take,hW]; omega,?_⟩
  exact (List.take_append_drop q W).symm.trans (congrArg (W.take q ++ ·)
    (hf.trans (by simp [List.ofFn_succ])))

omit hA in
theorem next_order : Order (q+1) := by
  intro W hW
  obtain ⟨B,x,i,j,c,d,hB,rfl⟩ := split_last W hW
  cases x with
  | none => exact normal_last h B hB _ _ _ _
  | some a => exact spatial_anywhere h B [i,j,c,d] a (by simp) (by simp [hB]; omega)

omit h hA in
theorem all_orders (q : ℕ) : Order q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => exact order_base
    | succ q => exact next_order (fun n hn => ih n (by omega))

end Curvature.Terminal.Slots
