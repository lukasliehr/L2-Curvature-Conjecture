import Curvature.Initial.Local.Maximal.Basic

/-!
# Recover graph regularity on a half-open interval

For Corollary 44.5, it suffices to glue the Sobolev paths and the
pointwise evolution equation. Their continuity and derivative bounds
supply the classical data on the whole half-open interval.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane slope rhs strip spatial)
open Parabolic.Continuation (domain ε₀)
open Sobolev (axis)

variable {a b t : ℝ} {S : WithTop ℝ} {g k : Field} {I J : Set ℝ}
    {f : Label → ℝ}

private theorem spatial_step (hu : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f (strip J))
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (spatial i f) (strip J) ∧
    ∀ w ∈ strip J, HasLineDerivAt ℝ (fun y => f (w.1,y)) (spatial i f w) w.2 (axis i) := by
  have hd (w : Label) (hw : w ∈ strip J) :
      HasLineDerivAt ℝ (fun y => f (w.1,y))
        (fderivWithin ℝ f (strip J) w (0,axis i)) w.2 (axis i) :=
    (((hf.differentiableOn (by simp) w hw).hasFDerivWithinAt.comp_hasFDerivAt (f := fun x => (w.1,x)) w.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2) (.of_forall fun _ => ⟨hw.1,mem_univ _⟩)).hasLineDerivAt (axis i))
  have he (w : Label) (hw : w ∈ strip J) :
      spatial i f w = fderivWithin ℝ f (strip J) w (0,axis i) := (hd w hw).lineDeriv
  refine ⟨((hf.fderivWithin (hu.prod uniqueDiffOn_univ) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0:ℝ),axis i)))).congr (fun w hw => he w hw),?_⟩
  intro w hw
  rw [he w hw]
  exact hd w hw

def ofPath (h : (a : WithTop ℝ) < S) (p : Continuation.Path (domain a S)) (hp : Solves g k p) :
    Continuation.Solution g k a S where
  span := h
  path := p
  dt := rhs g k p.height
  equation := fun _ _ => rfl
  regular := by
    have hi := domain_interior h
    have hc := domain_interval a S
    have hu := uniqueDiffOn_convex hc.convex hi
    have hs := joint p
    have hf (i) := spatial_step hu hs i
    have hf' (i j) := spatial_step hu (hf j).1 i
    refine ⟨hi,⟨hs.continuousOn,fun i => (hf i).2,fun i => (hf i).1.continuousOn,
      fun i j => (hf' i j).2,fun i j => (hf' i j).1.continuousOn⟩,hc,?_,hp,?_⟩
    · have he (w : Label) (hw : w ∈ strip (domain a S)) :
          rhs g k p.height w = fderivWithin ℝ p.height (strip (domain a S)) w (1,0) := by
        have h₁ := (hs.differentiableOn (by simp) w hw).hasFDerivWithinAt
        have h₂ : HasDerivWithinAt (fun s => p.height (s,w.2))
            (fderivWithin ℝ p.height (strip (domain a S)) w (1,0)) (domain a S) w.1 :=
          h₁.comp_hasDerivWithinAt (f := fun s => (s,w.2)) w.1
            (((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)).hasDerivWithinAt)
              (fun _ hz => ⟨hz,mem_univ _⟩)
        exact ((hp w.1 hw.1 w.2).derivWithin (hu w.1 hw.1)).symm.trans
          (h₂.derivWithin (hu w.1 hw.1))
      exact (((hs.fderivWithin (hu.prod uniqueDiffOn_univ)
        (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousOn).clm_apply
          (continuousOn_const (c := ((1:ℝ),(0:Plane))))).congr he
    · intro t ht
      have hn := hc.convex.nontrivial_iff_nonempty_interior.mpr hi
      simp [ht] at hn

def «prefix» (u : Continuation.Solution g k a S) (hab : a < b) (hb : (b:WithTop ℝ) ≤ S) :
    Continuation.Solution g k a ↑b :=
  let hs : domain a ↑b ⊆ domain a S := fun _ ht => ⟨ht.1,ht.2.trans_le hb⟩
  ofPath (WithTop.coe_lt_coe.mpr hab) (u.path.restrict hs)
    (fun _ ht y => (u.time_derivative (hs ht) y).mono hs)

variable {r₀ : Plane → ℝ} (u : Maximal g k a r₀ S)

include u in
theorem endpoint (hab : a < b) (hb : (b:WithTop ℝ) ≤ S) : b ∈ endpoints g k a r₀ := by
  refine ⟨«prefix» u.solution hab hb,u.initial,?_,?_⟩
  · exact fun _ ht => u.slope _ ⟨ht.1,ht.2.trans_le hb⟩
  · intro t ht y
    have hs : t ∈ domain a S := ⟨ht.1,ht.2.trans_le hb⟩
    exact (u.speed t hs y).trans_eq (u.solution.equation_at hs y)

end Curvature.Initial.Local.Maximal
