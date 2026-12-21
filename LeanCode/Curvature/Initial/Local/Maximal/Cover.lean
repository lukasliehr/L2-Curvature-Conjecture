import Curvature.Initial.Local.Maximal.Regular

/-!
# Gluing paths by local agreement

For Corollary 44.5 (`st:initial-local:maximal`), use actual
neighbourhoods relative to the final interval. At a join use one
whole path near the join, rather than matching jets at a single time.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane slope rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Hs)

abbrev Orders := ∀ j : ℕ, ℝ → H (j:ℝ)

variable {a b t : ℝ} {S T : WithTop ℝ} {g k : Field} {I J : Set ℝ}
    {r₀ : Plane → ℝ} {A : Orders}

def LocalPath (g k : Field) (J : Set ℝ) (A : Orders) (t : ℝ) : Prop :=
  ∃ (I : Set ℝ) (p : Continuation.Path I), I ∈ 𝓝[J] t ∧
    (∀ j, ContDiffOn ℝ ∞ (p.order j) I) ∧
    (∀ j, A j =ᶠ[𝓝[J] t] p.order j) ∧
    Solves g k p ∧ (∀ y, ‖Graph.slope p.height (t,y)‖ < ε₀) ∧ (∀ y, 0 < rhs g k p.height (t,y))

theorem local_solution (u : Continuation.Solution g k a S) (ht : t ∈ domain a S)
    (hs : ∀ y, ‖Graph.slope u.f (t,y)‖ < ε₀) (hv : ∀ y, 0 < u.dt (t,y))
    (hm : domain a S ∈ 𝓝[J] t) (he : ∀ j, A j =ᶠ[𝓝[J] t] u.path.order j) :
    LocalPath g k J A t :=
  ⟨_,u.path,hm,path_smooth u.path,he,solves u,hs,fun y =>
    (hv y).trans_eq (u.equation_at ht y)⟩

theorem glue (h : (a : WithTop ℝ) < S) (h₀ : ∀ y, Hs.realRepresentative (A 2 a) y = r₀ y)
    (hl : ∀ t ∈ domain a S, LocalPath g k (domain a S) A t) :
    ∃ u : Continuation.Solution g k a S, (∀ y, u.f (a,y) = a + r₀ y) ∧
      (∀ t ∈ domain a S, ∀ y, ‖Graph.slope u.f (t,y)‖ < ε₀) ∧
      (∀ t ∈ domain a S, ∀ y, 0 < u.dt (t,y)) := by
  let p : Continuation.Path (domain a S) :=
    { order := A
      common := by
        intro j t ht
        obtain ⟨I,q,hm,_,he,_⟩ := hl t ht
        rw [(he j).self_of_nhdsWithin ht,(he 0).self_of_nhdsWithin ht]
        exact q.common j t (mem_of_mem_nhdsWithin ht hm)
      smooth := by
        intro j a' b' _ hs t ht
        obtain ⟨I,q,hm,hq,he,_⟩ := hl t (hs ht)
        have hi := mem_of_mem_nhdsWithin (hs ht) hm
        exact (((hq j t hi).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq_of_mem
          (he j) (hs ht)).mono hs }
  have hx (t) (ht : t ∈ domain a S) (y) :
      HasDerivWithinAt (fun s => p.height (s,y)) (rhs g k p.height (t,y)) (domain a S) t ∧
        ‖Graph.slope p.height (t,y)‖ < ε₀ ∧ 0 < rhs g k p.height (t,y) := by
    obtain ⟨I,q,hm,_,he,hq,hs,hv⟩ := hl t ht
    have H (z) : (fun s => p.height (s,z)) =ᶠ[𝓝[domain a S] t] fun s => q.height (s,z) :=
      (he 2).mono fun s he' => congrArg (fun v => s + Hs.realRepresentative v z) he'
    have htv (z) : p.height (t,z) = q.height (t,z) := (H z).self_of_nhdsWithin ht
    rw [Continuation.Windows.slice_rhs g k htv,slice_slope htv]
    exact ⟨((hq t (mem_of_mem_nhdsWithin ht hm) y).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq_of_mem (H y) ht,hs y,hv y⟩
  exact ⟨ofPath h p (fun t ht y => (hx t ht y).1),fun y => congrArg (a + ·) (h₀ y),
    fun t ht y => (hx t ht y).2.1,fun t ht y => (hx t ht y).2.2⟩

end Curvature.Initial.Local.Maximal
