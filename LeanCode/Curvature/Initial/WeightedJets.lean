import Curvature.Initial.WeightedJets.Time
import Curvature.Initial.Local.Maximal.Regular

/-!
# Weighted jets of an incoming graph on compact times

Lemma `st:x3-067:weighted-jets`. A strictly larger finite time
gives the extension required by the closed-solution convention.
The mixed derivatives use ordinary spatial partials on each
slice and successive time derivatives on the closed interval.
-/

open Filter Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.WeightedJets

open Parabolic
open Parabolic.Graph (Field Plane Label)
open Parabolic.Continuation
open Parabolic.Continuation.Weighted (Incoming)
open Sobolev (MultiIndex axis)

variable {a b R lo hi : ℝ} {S : WithTop ℝ} {g k : Field}

theorem extend (u : Solution g k a S) (hab : a < b) (hb : (b:WithTop ℝ) < S) :
    ∃ v : ClosedSolution g k a b, v.f = u.f ∧ v.r = u.r := by
  obtain ⟨c,hc,hc'⟩ := Local.Maximal.later hb
  have he : (↑(b+(c-b)) : WithTop ℝ) ≤ S := by rw [add_sub_cancel]; exact hc'.le
  exact ⟨⟨hab.le,c-b,sub_pos.mpr hc,Local.Maximal.«prefix» u (hab.trans_le
    (le_add_of_nonneg_right (sub_nonneg.mpr hc.le))) he⟩,rfl,rfl⟩

theorem incoming (h : Data R lo hi g k) (v : ClosedSolution g k a b)
    (hab : a < b) (hz : ∀ y, v.r (a,y) = 0) :
    Incoming a b R univ ((v.extension.path.restrict v.inside).family hab).value := by
  let p := v.extension.path.restrict v.inside
  let F := p.family hab
  have he (l : E) (w : Label) (hw : w ∈ Graph.strip (Icc a b)) : F.value (l,w) = v.r w := by
    rw [Subsingleton.elim l 0]
    exact p.family_value hab hw
  refine ⟨hab,isOpen_univ,F.joint,fun _ hk hs => F.bounded hk hs,
    fun l _ y => (he l _ ⟨left_mem_Icc.mpr hab.le,mem_univ _⟩).trans (hz y),?_⟩
  exact fun l _ => ⟨g,k,lo,hi,h,v,he l⟩

theorem closed (h : Data R lo hi g k) (v : ClosedSolution g k a b)
    (hab : a < b) (hz : ∀ y, v.r (a,y) = 0) (j m : ℕ) (β : MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y,
      |derivative a b v.r j β t y| ≤ C * Weight.power (-(m:ℝ)) y := by
  let p := v.extension.path.restrict v.inside
  obtain ⟨C,hC,hb⟩ := decay (incoming h v hab hz) j m β
  refine ⟨C,hC,fun t ht y => ?_⟩
  have he (s : ℝ) (hs : s ∈ Icc a b) :
      (fun x => v.r (s,x)) = fun x => (p.family hab).value (0,s,x) :=
    funext fun _ => (p.family_value hab ⟨hs,mem_univ _⟩).symm
  have hd : derivative a b v.r j β t y =
      derivative a b (fun w => (p.family hab).value (0,w)) j β t y :=
    iteratedDerivWithin_congr (fun s hs =>
      congrArg (fun f => Mixed.derivs axis β f y) (he s hs)) ht
  rw [hd]
  exact hb t ht y

theorem weighted_jets (h : Data R lo hi g k) (u : Solution g k (-2) S)
    (hz : ∀ y, u.r (-2,y) = 0) (ha : -2 < b) (hb : (b:WithTop ℝ) < S)
    (j m : ℕ) (β : MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-2) b, ∀ y,
      |derivative (-2) b u.r j β t y| ≤ C * Weight.power (-(m:ℝ)) y := by
  obtain ⟨v,_,he⟩ := extend u ha hb
  rw [← he] at hz ⊢
  exact closed h v ha hz j m β

theorem local_weighted_jets (h : Data R lo hi g k)
    (u : Local.Solution g k (-2) (Continuation.domain (-2) S))
    (hz : ∀ y, u.r (-2,y) = 0) (ha : -2 < b) (hb : (b:WithTop ℝ) < S)
    (j m : ℕ) (β : MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-2) b, ∀ y,
      |derivative (-2) b u.r j β t y| ≤ C * Weight.power (-(m:ℝ)) y :=
  weighted_jets h u.toHalfOpen hz ha hb j m β

end Curvature.Initial.WeightedJets
