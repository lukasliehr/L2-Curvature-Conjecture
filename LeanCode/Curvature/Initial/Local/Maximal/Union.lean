import Curvature.Initial.Local.Maximal.Cover
import Curvature.Parabolic.Continuation.Uniqueness

/-!
# Union of the admissible initial solutions

Corollary 44.5(a) (`st:initial-local:maximal`). Each time belongs
to a strictly longer witness. Uniqueness identifies the chosen
Sobolev orders on an actual neighbourhood relative to the union.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Hs)

variable {a b t R : ℝ} {S T : WithTop ℝ} {g k : Field} {I J : Set ℝ}
    {r₀ : Plane → ℝ}

theorem agree (u : Maximal g k a r₀ S) (D : Prepared R g k) (q : Continuation.Path I)
    (h₁ : Icc a b ⊆ domain a S) (h₂ : Icc a b ⊆ I)
    (he : ∀ t ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s => q.height (s,y))
      (rhs g k q.height (t,y)) (Icc a b) t)
    (h₀ : ∀ y, q.height (a,y) = a + r₀ y) :
    EqOn u.solution.f q.height (strip (Icc a b)) :=
  Continuation.Path.unique_on D.continuation u.solution.path q h₁ h₂
    (fun _ ht y => (u.solution.time_derivative (h₁ ht) y).mono h₁)
    he (fun y => (u.initial y).trans (h₀ y).symm)

theorem unique (u : Maximal g k a r₀ S) (D : Prepared R g k) (v : Maximal g k a r₀ T) :
    EqOn u.solution.f v.solution.f (strip (domain a (min S T))) :=
  Continuation.Solution.unique D.continuation u.solution v.solution
    (fun y => (u.initial y).trans (v.initial y).symm)

theorem unique_interval (D : Prepared R g k) (p : Solution g k a I) (q : Solution g k a J)
    (h₀ : ∀ y, p.f (a,y) = q.f (a,y)) :
    EqOn p.f q.f (strip (I ∩ J)) := by
  rintro ⟨t,y⟩ ⟨⟨ht,ht'⟩,_⟩
  have hp := p.regular.time.interval.out p.first.1 ht
  have hq := q.regular.time.interval.out q.first.1 ht'
  exact Continuation.Path.unique_on D.continuation p.path q.path hp hq
    (fun _ hs z => (p.equation_at (hp hs) z).mono hp)
    (fun _ hs z => (q.equation_at (hq hs) z).mono hq) h₀
    (show (t,y) ∈ strip (Icc a t) from ⟨right_mem_Icc.mpr (p.first.2 ht),mem_univ _⟩)

theorem supremum (u : Maximal g k a r₀ S) :
    IsLUB ((fun b : ℝ => (b : WithTop ℝ)) '' endpoints g k a r₀) S := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact u.greatest b hb
  intro T ht
  by_contra! h
  obtain ⟨B,h₁,h₂⟩ := exists_between (max_lt u.solution.span h)
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp h₂.ne_top
  obtain ⟨hb,hT⟩ := max_lt_iff.mp h₁
  exact hT.not_ge (ht ⟨b,u.endpoint (WithTop.coe_lt_coe.mp hb) h₂.le,rfl⟩)

theorem eq_endpoint (u : Maximal g k a r₀ S) (v : Maximal g k a r₀ T) : S = T :=
  u.supremum.unique v.supremum

private theorem terminal (hn : (endpoints g k a r₀).Nonempty) :
    ∃ S : WithTop ℝ, (a : WithTop ℝ) < S ∧
      (∀ b ∈ endpoints g k a r₀, (b : WithTop ℝ) ≤ S) ∧
      ∀ t ∈ domain a S, ∃ b ∈ endpoints g k a r₀, t < b := by
  by_cases hb : BddAbove (endpoints g k a r₀)
  · have hn' := hn
    obtain ⟨b,hb'⟩ := hn'
    have hle := le_csSup hb hb'
    obtain ⟨u,_⟩ := hb'
    refine ⟨↑(sSup (endpoints g k a r₀)),
      u.span.trans_le (WithTop.coe_le_coe.mpr hle),
      fun _ hh => WithTop.coe_le_coe.mpr (le_csSup hb hh),?_⟩
    exact fun _ ht => (lt_csSup_iff hb hn).mp (WithTop.coe_lt_coe.mp ht.2)
  exact ⟨⊤,WithTop.coe_lt_top _,fun _ _ => le_top,
    fun t _ => not_bddAbove_iff.mp hb t⟩

theorem union (D : Prepared R g k) (hn : (endpoints g k a r₀).Nonempty) :
    ∃ S : WithTop ℝ, Nonempty (Maximal g k a r₀ S) := by
  classical
  obtain ⟨S,hS,hmax,hex⟩ := terminal hn
  choose B hB ht using hex
  choose u h₀ hs hv using (show ∀ t (h : t ∈ domain a S),
      ∃ v : Continuation.Solution g k a ↑(B t h),
        (∀ y, v.f (a,y) = a + r₀ y) ∧
        (∀ s ∈ domain a ↑(B t h), ∀ y, ‖Graph.slope v.f (s,y)‖ < ε₀) ∧
        (∀ s ∈ domain a ↑(B t h), ∀ y, 0 < v.dt (s,y)) from hB)
  let A : Orders := fun j t => if h : t ∈ domain a S then (u t h).path.order j t else 0
  have ha : a ∈ domain a S := ⟨le_rfl,hS⟩
  have hi (y : Plane) : Hs.realRepresentative (A 2 a) y = r₀ y := by
    dsimp only [A]
    rw [dif_pos ha]
    exact add_left_cancel (h₀ a ha y)
  have hl (t) (h : t ∈ domain a S) : LocalPath g k (domain a S) A t := by
    have hm : domain a ↑(B t h) ∈ 𝓝[domain a S] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (ht t h))]
        with s hs hs' using ⟨hs.1,WithTop.coe_lt_coe.mpr hs'⟩
    have hx : t ∈ domain a ↑(B t h) := ⟨h.1,WithTop.coe_lt_coe.mpr (ht t h)⟩
    refine local_solution (u t h) hx (hs t h t hx) (hv t h t hx) hm ?_
    intro j
    filter_upwards [self_mem_nhdsWithin,hm] with s h' hs'
    dsimp only [A]
    rw [dif_pos h']
    have hy : s ∈ domain a ↑(B s h') := ⟨h'.1,WithTop.coe_lt_coe.mpr (ht s h')⟩
    refine slice_order _ _ hy hs' ?_ j
    intro y
    exact Continuation.Solution.unique D.continuation (u s h') (u t h)
      (fun z => (h₀ s h' z).trans (h₀ t h z).symm)
      (show (s,y) ∈ strip (domain a (min (↑(B s h')) (↑(B t h)))) from
        ⟨⟨h'.1,lt_min hy.2 hs'.2⟩,mem_univ _⟩)
  obtain ⟨v,hv'⟩ := glue hS hi hl
  exact ⟨S,⟨v,hv'.1,hv'.2.1,hv'.2.2,hmax⟩⟩

end Curvature.Initial.Local.Maximal
