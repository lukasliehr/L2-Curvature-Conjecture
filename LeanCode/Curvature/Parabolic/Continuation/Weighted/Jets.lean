import Curvature.Parabolic.Continuation.Decay

/-!
# Restricting mixed derivatives to a spatial slice

The actual spatial derivative of a mixed jet at a time face is
obtained by prepending the corresponding ambient direction. The
restriction uses only the smoothness assumed in
`sc:paracont:weighted`.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Weighted

open Pointwise (Point strip)
open Graph (Plane)
open Sobolev (directional axis MultiIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {P : Set E} {r : Point E → ℝ} {n : ℕ}
    (hab : a < b) (ho : IsOpen P) (hs : ContDiffOn ℝ ∞ r (strip a b P))
    {p : E} {t : ℝ}

include hab ho hs

theorem smooth_jet (v : Fin n → Point E) :
    ContDiffOn ℝ ∞ (Decay.jet a b P r v) (strip a b P) := by
  have hu := Decay.unique hab ho
  induction n with
  | zero => exact hs
  | succ n ih =>
    have hc := ih (Fin.tail v)
    refine ((hc.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := v 0))).congr ?_
    intro z hz
    have hh := Decay.jet_derivative hu hs (Fin.tail v) hz
      (hc.differentiableOn (by simp) _ hz).hasFDerivWithinAt (v 0)
    rw [Fin.cons_self_tail] at hh
    exact hh.symm

def slice (a b : ℝ) (P : Set E) (r : Point E → ℝ) {n : ℕ}
    (v : Fin n → Point E) (p : E) (t : ℝ) (y : Plane) := Decay.jet a b P r v (p,t,y)

theorem slice_smooth (v : Fin n → Point E) (hp : p ∈ P) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (slice a b P r v p t) :=
  contDiffOn_univ.mp ((smooth_jet hab ho hs v).comp
    (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    (fun _ _ => ⟨hp,ht,mem_univ _⟩))

theorem slice_step (v : Fin n → Point E) (hp : p ∈ P) (ht : t ∈ Icc a b) (x u : Plane) :
    fderiv ℝ (slice a b P r v p t) x u = slice a b P r (Fin.cons (0,0,u) v) p t x := by
  have hm (y : Plane) : (p,t,y) ∈ strip a b P := ⟨hp,ht,mem_univ _⟩
  have hd := ((smooth_jet hab ho hs v).differentiableOn (by simp) _ (hm x)).hasFDerivWithinAt
  have hf := (hasFDerivAt_const (𝕜 := ℝ) p x).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  have he := (hd.comp_hasFDerivAt x hf (Eventually.of_forall hm)).fderiv
  exact (DFunLike.congr_fun he u).trans
    (Decay.jet_derivative (Decay.unique hab ho) hs v (hm x) hd (0,0,u))

theorem extra_directions (v : Fin n → Point E) (l : List Plane) :
    ∃ (m : ℕ) (u : Fin m → Point E), ∀ p ∈ P, ∀ t ∈ Icc a b,
      directional l (slice a b P r v p t) = slice a b P r u p t := by
  induction l with
  | nil => exact ⟨n,v,fun _ _ _ _ => rfl⟩
  | cons w l ih =>
    obtain ⟨m,u,hu⟩ := ih
    refine ⟨m+1,Fin.cons (0,0,w) u,fun p hp t ht => ?_⟩
    rw [directional,hu p hp t ht]
    exact funext fun x => slice_step hab ho hs u hp ht x w

variable [FiniteDimensional ℝ E]

theorem extra_rapid (hb : Decay.Bounded a b P r) (hr : Decay.Rapid a b P r)
    (v : Fin n → Point E) (ν : MultiIndex 2) :
    Decay.Rapid a b P
      (fun z => Mixed.derivs axis ν (slice a b P r v z.1 z.2.1) z.2.2) := by
  obtain ⟨m,u,hu⟩ := extra_directions hab ho hs v ((Mixed.word ν).map axis)
  intro K hk hK N hN
  obtain ⟨C,hC,h⟩ := Decay.jets hab ho hs hb hr m u K hk hK N hN
  refine ⟨C,hC,fun x hx => ?_⟩
  dsimp only
  rw [Mixed.derivs,hu _ (hK hx.1) _ hx.2.1]
  exact h x hx

end Curvature.Parabolic.Continuation.Weighted
