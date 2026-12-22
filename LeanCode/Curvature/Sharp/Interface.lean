import Curvature.Sharp.Interface.Slice

/-!
# Representatives for geometric input fields

Definition `st:sharp-b:interface` (M). Choose a joint Borel version
only for the mixed-norm convention. For any two versions the time
sections agree almost everywhere in the geometric pivot, including
the convention on inadmissible sections. No such replacement is
made for independently prescribed lists.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.Interface
open Frame (Leaf)
open Heat.Parameter (Time completed Lists)

variable {T K : ℝ} {p q : ℕ} (L : Time T → Leaf K) {F G : Field T p q}

theorem independent (h : F =ᵐ[measure T] G) :
    ∀ᵐ t ∂dt T,
      ((fun x => F (t,x)) =ᵐ[(L t).P.μ] fun x => G (t,x)) ∧
      (admissible L F t ↔ admissible L G t) ∧
      lists L F t = lists L G t ∧ input L F t = input L G t := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  have he : (fun x => entries L F (t,x)) =ᵐ[volume] fun x => entries L G (t,x) :=
    ht.mono fun x hx => congrArg (Frame.components ((L t).e x) p q) hx
  have ha : admissible L F t ↔ admissible L G t :=
    memLp_congr_ae ((L t).P.ae_iff.mpr he)
  have hl : lists L F t = lists L G t := by
    by_cases hF : admissible L F t
    · exact Lp.ext ((lists_ae L F hF).trans (he.trans (lists_ae L G (ha.mp hF)).symm))
    · rw [lists_zero _ _ hF, lists_zero _ _ (mt ha.mpr hF)]
  exact ⟨(L t).P.ae_iff.mpr ht,ha,hl,congrArg ((L t).read (p+q)).symm hl⟩

theorem operators_agree {Y : Time T → Type*}
    (A : ∀ t, (L t).Pivot (p+q) → Y t) (h : F =ᵐ[measure T] G) :
    ∀ᵐ t ∂dt T, A t (input L F t) = A t (input L G t) :=
  (independent L h).mono fun t ht => congrArg (A t) ht.2.2.2

theorem versions_agree {V : Field T p q} (hF : V =ᵐ[measure T] F) (hG : V =ᵐ[measure T] G) :
    lists L F =ᵐ[dt T] lists L G :=
  (independent L (hF.symm.trans hG)).mono fun _ ht => ht.2.2.1

theorem represents (hF : Lebesgue F) (hg : ∀ᵐ t ∂dt T, admissible L F t) :
    ∀ᵐ t ∂dt T, admissible L (version F hF) t ∧
      ((L t).tensor p q (input L (version F hF) t) =ᵐ[(L t).P.μ] fun x => F (t,x)) ∧
      (⇑(lists L (version F hF) t) =ᵐ[volume] fun x => entries L F (t,x)) := by
  filter_upwards [independent L (version_ae hF),hg] with t ht hgood
  rw [← ht.2.2.1,← ht.2.2.2]
  exact ⟨ht.2.1.mp hgood,input_tensor L F hgood,lists_ae L F hgood⟩

variable {L}

theorem supply (hL : Joint L) (hF : Lebesgue F) :
    let V := version F hF
    Borel V ∧ F =ᵐ[measure T] V ∧ MeasurableSet {t | admissible L V t} ∧
    StronglyMeasurable[completed T] (lists L V) ∧
    (∀ t, admissible L V t → ⇑(input L V t) =ᵐ[(L t).P.μ] fun x => entries L V (t,x)) ∧
    (∀ t, ¬admissible L V t → input L V t = 0) :=
  ⟨version_borel hF,version_ae hF,hL.good (version_borel hF),
    hL.completed_lists (version_borel hF),fun _ => input_ae L _,fun _ => input_zero L _⟩

end Curvature.Sharp.Interface
