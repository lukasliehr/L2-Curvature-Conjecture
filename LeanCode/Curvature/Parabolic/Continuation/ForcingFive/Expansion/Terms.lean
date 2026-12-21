import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Basic
import Curvature.Parabolic.Continuation.Threshold

/-!
# Ordered Leibniz terms and multiplicities

Four terms differentiate the coefficient, including one for each
slope coordinate. The others differentiate one existing slope factor.
No duplicates are removed in this enumeration.
-/

noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive.Expansion

def initial : List Term :=
  [⟨some (0,0),[],[⟨[0],0⟩]⟩,⟨some (0,1),[],[⟨[0],1⟩]⟩,
   ⟨some (1,0),[],[⟨[1],0⟩]⟩,⟨some (1,1),[],[⟨[1],1⟩]⟩,⟨none,[],[]⟩]

def hits (i : Fin 2) : List Factor → List (List Factor)
  | [] => []
  | f :: fs => (⟨i::f.word,f.comp⟩::fs) :: (hits i fs).map (f :: ·)

def step (i : Fin 2) (t : Term) : List Term :=
  ⟨t.label,.y i :: t.partials,t.factors⟩ ::
  ⟨t.label,.z :: t.partials,⟨[],i⟩ :: t.factors⟩ ::
  ⟨t.label,.p 0 :: t.partials,⟨[i],0⟩ :: t.factors⟩ ::
  ⟨t.label,.p 1 :: t.partials,⟨[i],1⟩ :: t.factors⟩ ::
  (hits i t.factors).map (fun fs => ⟨t.label,t.partials,fs⟩)

def terms : List (Fin 2) → List Term
  | [] => initial
  | i :: l => (terms l).flatMap (step i)

theorem hits_length (i : Fin 2) (fs : List Factor) : (hits i fs).length = fs.length := by
  induction fs <;> simp [hits, *]

theorem hit_properties {i : Fin 2} {fs gs : List Factor} (h : gs ∈ hits i fs) :
    gs.length = fs.length ∧
    (gs.map fun f => f.word.length).sum = (fs.map fun f => f.word.length).sum + 1 ∧
    ((∀ f ∈ fs, 0 < f.word.length) → ∀ g ∈ gs, 0 < g.word.length) := by
  induction fs generalizing gs with
  | nil => simp [hits] at h
  | cons f fs ih =>
    rw [hits,List.mem_cons] at h
    rcases h with rfl|h
    · simp [Nat.add_right_comm]
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨hl,hw,hp⟩ := ih hu
    simp only [List.length_cons,hl,List.map_cons,List.sum_cons,hw,Nat.add_assoc,
      List.forall_mem_cons,true_and]
    exact fun h => ⟨h.1,hp h.2⟩

theorem initial_good {t : Term} (ht : t ∈ initial) : Good 0 t := by
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> simp [Term.weight]

theorem step_good {n : ℕ} {t u : Term} {i : Fin 2} (ht : Good n t) (hu : u ∈ step i t) :
    Good (n+1) u := by
  obtain ⟨ha,hb,hc,hd,he⟩ := ht
  simp only [step,List.mem_cons,List.mem_map] at hu
  rcases hu with rfl|rfl|rfl|rfl|⟨fs,hfs,rfl⟩
  · exact ⟨Nat.succ_le_succ ha,hb.trans (Nat.le_succ _),hc.trans (Nat.le_succ _),
      fun hz => ⟨(hd hz).1,by simpa [Letter.isP] using (hd hz).2⟩,
      fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le hc) h)⟩
  · refine ⟨Nat.succ_le_succ ha,Nat.succ_le_succ hb,?_,?_,?_⟩
    · simpa [Term.weight] using hc.trans (Nat.le_succ _)
    · intro hz
      have hh := hd (by simpa [Term.weight] using hz)
      exact ⟨hh.1,by simpa [Letter.isP] using hh.2⟩
    · intro h
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le hc) (by simpa [Term.weight] using h))
  · refine ⟨Nat.succ_le_succ ha,Nat.succ_le_succ hb,?_,?_,?_⟩
    · simpa [Term.weight,Nat.one_add] using Nat.succ_le_succ hc
    · simp [Term.weight]
    · intro h
      have hh := he (by simpa [Term.weight,Nat.one_add] using h)
      simpa [Letter.isP] using hh
  · refine ⟨Nat.succ_le_succ ha,Nat.succ_le_succ hb,?_,?_,?_⟩
    · simpa [Term.weight,Nat.one_add] using Nat.succ_le_succ hc
    · simp [Term.weight]
    · intro h
      have hh := he (by simpa [Term.weight,Nat.one_add] using h)
      simpa [Letter.isP] using hh
  · obtain ⟨hl,hw,hp⟩ := hit_properties hfs
    refine ⟨ha.trans (Nat.le_succ _),hl.trans_le (hb.trans (Nat.le_succ _)),
      hw.trans_le (Nat.succ_le_succ hc),?_,?_⟩
    · simp [Term.weight,hw]
    · intro h
      obtain ⟨he₁,he₂,he₃,he₄⟩ := he (Nat.succ.inj (hw.symm.trans h))
      exact ⟨he₁,he₂,hp he₃,hl.trans he₄⟩

theorem good {l : List (Fin 2)} {t : Term} (ht : t ∈ terms l) : Good l.length t := by
  induction l generalizing t with
  | nil => exact initial_good ht
  | cons i l ih =>
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    exact step_good (ih hu) ht

private theorem step_length (i : Fin 2) (ts : List Term)
    (h : ∀ t ∈ ts, t.factors.length ≤ 5) : (ts.flatMap (step i)).length ≤ ts.length * 10 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hh := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    have ht := h t List.mem_cons_self
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have he : (step i t).length = t.factors.length + 4 := by simp [step,hits_length]
    rw [he]
    omega

theorem count_bound {l : List (Fin 2)} (hl : l.length ≤ 5) :
    (terms l).length ≤ 5 * 10^l.length := by
  induction l with
  | nil => simp [terms,initial]
  | cons i l ih =>
    rw [terms,List.length_cons,pow_succ,← mul_assoc]
    rw [List.length_cons] at hl
    exact (step_length i (terms l) fun _ ht => (good ht).factors.trans hl).trans
      (Nat.mul_le_mul_right _ (ih (by omega)))

theorem count {l : List (Fin 2)} (hl : l.length ≤ 5) :
    (terms l).length ≤ Threshold.Nstar :=
  (count_bound hl).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl))

end Curvature.Parabolic.Continuation.ForcingFive.Expansion
