import Curvature.Geometry.LocalInverse

/-!
# Smooth inversion with Euclidean parameters

Lemma 69.13, `st:xb-093:parameter-inverse`. The joint map retains
the parameter as its first coordinate. Both Euclidean spaces may
have dimension zero.
-/

open Set
open scoped ContDiff

namespace Curvature.Optical

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set (P × E)} {F : P × E → E} {q : P × E}

private theorem parameter_injective (hd : DifferentiableAt ℝ F q)
    (hi : (fderiv ℝ (fun x => F (q.1,x)) q.2).IsInvertible) :
    Function.Injective (fderiv ℝ (fun z => (z.1,F z)) q) := by
  have hs : fderiv ℝ (fun x => F (q.1,x)) q.2 =
      (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ P E) :=
    (hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  rw [hs] at hi
  rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv]
  rintro ⟨p,x⟩ ⟨r,y⟩ h
  have hp : p = r := congrArg Prod.fst h
  subst r
  have he : fderiv ℝ F q (p,x) = fderiv ℝ F q (p,y) := congrArg Prod.snd h
  have hv : (p,x) - (p,y) = ((0:P),x) - (0,y) := by simp
  refine Prod.ext rfl (hi.injective ?_)
  change fderiv ℝ F q (0,x) = fderiv ℝ F q (0,y)
  rw [← sub_eq_zero,← map_sub,← hv,map_sub,he,sub_self]

theorem parameter_inverse [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (ho : IsOpen O) (hq : q ∈ O) (hf : ContDiffOn ℝ ∞ F O)
    (hi : (fderiv ℝ (fun x => F (q.1,x)) q.2).IsInvertible) :
    ∃ (U V : Set (P × E)) (H : P × E → E),
      IsOpen U ∧ q ∈ U ∧ U ⊆ O ∧ IsOpen V ∧ (q.1,F q) ∈ V ∧ ContDiffOn ℝ ∞ H V ∧
      (∀ z ∈ U, (z.1,F z) ∈ V ∧ H (z.1,F z) = z.2) ∧
      ∀ z ∈ V, (z.1,H z) ∈ U ∧ F (z.1,H z) = z.2 := by
  have hd := (hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
  obtain ⟨e,he,hq',hu,_,hg⟩ := smoothLocalInverse_of_injective ho hq
    (contDiffOn_fst.prodMk hf) (by simp) (parameter_injective hd hi)
  have ef (z) : e z = (z.1,F z) := congrFun he z
  refine ⟨e.source,e.target,fun z => (e.symm z).2,e.open_source,hq',hu,e.open_target,
    (ef q) ▸ e.map_source hq',hg.snd,?_,?_⟩
  · intro z hz
    rw [← ef]
    exact ⟨e.map_source hz,congrArg Prod.snd (e.left_inv hz)⟩
  · intro z hz
    have h := e.right_inv hz
    rw [ef] at h
    have hp := congrArg Prod.fst h
    have hx := congrArg Prod.snd h
    rw [← hp]
    exact ⟨e.map_target hz,hx⟩

end Curvature.Optical
