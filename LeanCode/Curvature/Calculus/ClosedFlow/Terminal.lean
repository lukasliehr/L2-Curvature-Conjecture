import Curvature.Calculus.ClosedFlow.Continuation

/-!
# Terminal data depending on an open set of parameters

Use the augmented system with constant parameter and prescribe data at
the upper end. A bound on every closed solution segment suffices for
continuation, with a different compact ball allowed at each parameter.

See `st:fm094-1:closed-flow`.
-/

open Filter Set Metric
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Optical

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b s : ℝ} {D : Set P} {V : ℝ × E × P → E} {u : P → E}
    {I : Set ℝ} {z w : ℝ → E} {p : P}

def augmented (V : ℝ × E × P → E) (y : ℝ × E × P) : E × P := (V y,0)

private theorem lift_solution (hp : p ∈ D) (hc : I.OrdConnected) (hi : I ⊆ Icc a b)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (V (t,z t,p)) I t) (hs : s ∈ I) :
    Solution (Icc a b ×ˢ univ ×ˢ D) (augmented V) I (fun t => (z t,p)) :=
  ⟨⟨s,hs⟩,hc,(show ContinuousOn z I from fun _ ht => (hz _ ht).continuousWithinAt).prodMk
    continuousOn_const,fun _ ht => ⟨hi ht,trivial,hp⟩,fun _ t ht =>
      (hz _ ht).prodMk (hasDerivAt_const t p).hasDerivWithinAt⟩

theorem parameter_constant {y : ℝ → E × P} {O : Set E}
    (hy : Solution (Icc a b ×ˢ O ×ˢ D) (augmented V) I y)
    (hs : s ∈ I) (he : (y s).2 = p) :
    ∀ t ∈ I, (y t).2 = p := by
  intro t ht
  have hd (r) (hr : r ∈ I) :
      HasDerivWithinAt (fun u => (y u).2) (0:P) I r :=
    (ContinuousLinearMap.snd ℝ E P).hasFDerivAt.comp_hasDerivWithinAt r
      (hy.hasDerivWithinAt r hr)
  have h := hy.interval.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:P)) hd (C := 0) (fun _ _ => by simp) hs ht
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))).trans he

theorem parameter_derivative {y : ℝ → E × P} {O : Set E}
    (hy : Solution (Icc a b ×ˢ O ×ˢ D) (augmented V) I y)
    (hs : s ∈ I) (he : (y s).2 = p) :
    ∀ t ∈ I, HasDerivWithinAt (fun r => (y r).1) (V (t,(y t).1,p)) I t := by
  intro t ht
  have hd : HasDerivWithinAt (fun r => (y r).1) (V (t,y t)) I t :=
    (ContinuousLinearMap.fst ℝ E P).hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt t ht)
  rw [← parameter_constant hy hs he t ht]
  exact hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem unique (hab : a ≤ b) (ho : IsOpen D)
    (hV : ContDiffOn ℝ ∞ V (Icc a b ×ˢ univ ×ˢ D)) (hp : p ∈ D)
    (hc : I.OrdConnected) (hi : I ⊆ Icc a b)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (V (t,z t,p)) I t)
    (hw : ∀ t ∈ I, HasDerivWithinAt w (V (t,w t,p)) I t)
    (hs : s ∈ I) (he : z s = w s) : EqOn z w I := by
  rcases hab.eq_or_lt with rfl|hab
  · intro r hr
    have hh : r = s := by
      exact (le_antisymm (hi hr).2 (hi hr).1).trans (le_antisymm (hi hs).2 (hi hs).1).symm
    rwa [hh]
  have h₁ := clamp_solution (lift_solution hp hc hi hz hs)
  have h₂ := clamp_solution (lift_solution hp hc hi hw hs)
  have hv := clamp_spatial hab (isOpen_univ.prod ho) (hV.prodMk (contDiffOn_const (c := (0:P))))
  have h := h₁.unique h₂ (isOpen_univ.prod (isOpen_univ.prod ho)) hv le_top hs (Prod.ext he rfl)
  exact fun _ ht => congrArg Prod.fst (h ht)

theorem solve_terminal (hab : a < b) (ho : IsOpen D)
    (hV : ContDiffOn ℝ ∞ V (Icc a b ×ˢ univ ×ˢ D))
    (hu : ContDiffOn ℝ ∞ u D)
    (hb : ∀ p ∈ D, ∃ C : ℝ, ∀ c ∈ Icc a b, ∀ z : ℝ → E, z b = u p →
      (∀ t ∈ Icc c b, HasDerivWithinAt z (V (t,z t,p)) (Icc c b) t) →
      ∀ t ∈ Icc c b, ‖z t‖ ≤ C) :
    ∃ Z : ℝ × P → E, ContDiffOn ℝ ∞ Z (Icc a b ×ˢ D) ∧
      ∀ p ∈ D, Z (b,p) = u p ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s => Z (s,p)) (V (t,Z (t,p),p)) (Icc a b) t := by
  let O := (univ : Set E) ×ˢ D
  let W := augmented V
  have hO : IsOpen O := isOpen_univ.prod ho
  have hW : ContDiffOn ℝ ∞ W (Icc a b ×ˢ O) := hV.prodMk contDiffOn_const
  have hs : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  let x (p : P) := (u p,p)
  let Y (p : P) := path a b O W b (x p)
  let J (p : P) := times a b O W b (x p)
  have hx (p) (hp : p ∈ D) : x p ∈ O := ⟨trivial,hp⟩
  have hm (p) (hp : p ∈ D) :
      MaximalSolution (Icc a b ×ˢ O) W b (x p) (J p) (Y p) :=
    maximal hab hO hW hs (hx p hp)
  have hfull (p) (hp : p ∈ D) : Icc a b ⊆ J p := by
    obtain ⟨C,hC⟩ := hb p hp
    have h := hm p hp
    have he := h.initial.2
    have ht := h.initial.1
    have hpar : ∀ t ∈ J p, (Y p t).2 = p := parameter_constant h.solution ht (congrArg Prod.snd he)
    have hder := parameter_derivative h.solution ht (congrArg Prod.snd he)
    apply covers hab hO hW hs (hx p hp)
      ((isCompact_closedBall (0:E) C).prod (isCompact_singleton (x := p)))
      (fun z hz => ⟨trivial,by rw [show z.2 = p from hz.2]; exact hp⟩)
    intro c hc
    have hi := h.solution.interval.out hc ht
    have h' := hC c (h.solution.graph c hc).1 (fun t => (Y p t).1) (congrArg Prod.fst he)
      (fun t hv => (hder t (hi hv)).mono hi) c (left_mem_Icc.mpr (h.solution.graph c hc).1.2)
    exact ⟨mem_closedBall_zero_iff.mpr h',hpar _ hc⟩
  let L : ℝ × P → ℝ × E × P := fun q => (q.1,x q.2)
  have hL : ContDiffOn ℝ ∞ L (Icc a b ×ˢ D) :=
    contDiffOn_fst.prodMk ((hu.comp contDiffOn_snd (fun _ hz => hz.2)).prodMk contDiffOn_snd)
  have hmap : MapsTo L (Icc a b ×ˢ D) (domain a b O W b) :=
    fun z hz => mem_domain.mpr (hfull z.2 hz.2 hz.1)
  refine ⟨fun z => (Y z.2 z.1).1,((smooth_eval hab hO hW b).comp hL hmap).fst,fun p hp => ?_⟩
  have h := hm p hp
  have hd := parameter_derivative h.solution h.initial.1 (congrArg Prod.snd h.initial.2)
  exact ⟨congrArg Prod.fst h.initial.2, fun t ht => (hd t (hfull p hp ht)).mono (hfull p hp)⟩

end Curvature.Calculus.ClosedFlow
