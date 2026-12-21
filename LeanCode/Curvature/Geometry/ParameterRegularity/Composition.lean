import Curvature.Geometry.ParameterRegularity.Basic

/-!
# Smooth functions of parameter-dependent spatial derivatives

For `st:fd010-1:parameter-calculus`, replace a spatial derivative of a
composite by a smooth evaluation on the pair of the original field and
its spatial derivative. Iteration handles every finite word without
assuming any second time derivative.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} {U : Set (Domain d)}
    {f : ℝ × Domain d → E} {g : ℝ × Domain d → F} {V : Set E} {Φ : E → F}

theorem Level.prod_space (hf : Level I U f) (hg : Level I U g) (i : Fin d)
    {t : ℝ} (ht : t ∈ I) {x : Domain d} (hx : x ∈ U) :
    HasLineDerivAt ℝ (fun y => (f (t,y),g (t,y))) (space i f (t,x),space i g (t,x)) x (axis i) :=
  HasDerivAt.prodMk (hf.hasSpace i _ ht _ hx) (hg.hasSpace i _ ht _ hx)

theorem Level.prod (hf : Level I U f) (hg : Level I U g) (hI : UniqueDiffOn ℝ I) :
    Level I U (fun z => (f z,g z)) := by
  have hd (t) (ht : t ∈ I) (x) (hx : x ∈ U) :=
    (hf.hasTime t ht x hx).prodMk (hg.hasTime t ht x hx)
  refine ⟨hf.continuous.prodMk hg.continuous,?_,?_,?_⟩
  · intro i t ht x hx
    have hh := hf.prod_space hg i ht hx
    rw [show space i (fun z => (f z,g z)) (t,x) = _ from hh.lineDeriv]
    exact hh
  · intro t ht x hx
    have hh := hd _ ht _ hx
    rw [time,hh.derivWithin (hI t ht)]
    exact hh
  · exact (hf.continuousTime.prodMk hg.continuousTime).congr fun z hz =>
      (hd _ hz.1 _ hz.2).derivWithin (hI z.1 hz.1)

theorem Regular.prod (hf : Regular I U f) (hg : Regular I U g) :
    Regular I U (fun z => (f z,g z)) := by
  have he (l) : EqOn (spatial l (fun z => (f z,g z)))
      (fun z => (spatial l f z,spatial l g z)) (I ×ˢ U) := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      exact fun _ hz => (space_congr hf.openSpace ih i hz).trans
        (((hf.level l).prod_space (hg.level l) i hz.1 hz.2).lineDeriv)
  exact ⟨hf.interval,hf.nonempty,hf.openSpace,fun l =>
    ((hf.level l).prod (hg.level l) hf.uniqueDiff).replace hf.openSpace hf.uniqueDiff (he l)⟩

theorem Level.comp_space (hf : Level I U f) (ho : IsOpen V) (hΦ : ContDiffOn ℝ ∞ Φ V)
    (hm : MapsTo f (I ×ˢ U) V) (i : Fin d) {t : ℝ} (ht : t ∈ I)
    {x : Domain d} (hx : x ∈ U) :
    HasLineDerivAt ℝ (fun y => Φ (f (t,y))) (fderiv ℝ Φ (f (t,x)) (space i f (t,x))) x (axis i) :=
  AlongMap.line_comp (hf.hasSpace i _ ht _ hx)
    ((hΦ.contDiffAt (ho.mem_nhds (hm ⟨ht,hx⟩))).differentiableAt (by simp))

theorem Level.comp (hf : Level I U f) (hI : UniqueDiffOn ℝ I) (ho : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ V) (hm : MapsTo f (I ×ˢ U) V) :
    Level I U (Φ ∘ f) := by
  have hd (t) (ht : t ∈ I) (x) (hx : x ∈ U) :
      HasDerivWithinAt (fun s => Φ (f (s,x)))
        (fderiv ℝ Φ (f (t,x)) (time I f (t,x))) I t :=
    ((hΦ.contDiffAt (ho.mem_nhds (hm ⟨ht,hx⟩))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hf.hasTime t ht x hx)
  refine ⟨hΦ.continuousOn.comp hf.continuous hm,?_,?_,?_⟩
  · intro i t ht x hx
    have hh := hf.comp_space ho hΦ hm i ht hx
    rw [show space i (Φ ∘ f) (t,x) = _ from hh.lineDeriv]
    exact hh
  · intro t ht x hx
    have hh := hd _ ht _ hx
    rw [time]
    exact (hh.derivWithin (hI t ht)).symm ▸ hh
  · have hc := (hΦ.continuousOn_fderiv_of_isOpen ho (by simp)).comp hf.continuous hm
    exact (hc.clm_apply hf.continuousTime).congr fun z hz =>
      (hd _ hz.1 _ hz.2).derivWithin (hI z.1 hz.1)

private theorem comp_word (hf : Regular I U f) (ho : IsOpen V) (hΦ : ContDiffOn ℝ ∞ Φ V)
    (hm : MapsTo f (I ×ˢ U) V) (l : List (Fin d)) :
    Level I U (spatial l (Φ ∘ f)) := by
  induction l using List.reverseRecOn generalizing E with
  | nil => exact hf.base.comp hf.uniqueDiff ho hΦ hm
  | append_singleton l i ih =>
    let A : E × E → F := fun z => fderiv ℝ Φ z.1 z.2
    have ha : ContDiffOn ℝ ∞ A (V ×ˢ univ) :=
      ((hΦ.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp
        contDiffOn_fst (fun _ hx => hx.1)).clm_apply contDiffOn_snd
    have hw := hf.prod (hf.space i)
    have hmap : MapsTo (fun z => (f z,space i f z)) (I ×ˢ U) (V ×ˢ univ) :=
      fun z hz => ⟨hm hz,mem_univ _⟩
    rw [spatial_append]
    refine (ih hw (ho.prod isOpen_univ) ha hmap).replace hf.openSpace hf.uniqueDiff
      (spatial_congr hf.openSpace ?_ l)
    exact fun z hz => (hf.base.comp_space ho hΦ hm i hz.1 hz.2).lineDeriv

theorem Regular.comp (hf : Regular I U f) (ho : IsOpen V) (hΦ : ContDiffOn ℝ ∞ Φ V)
    (hm : MapsTo f (I ×ˢ U) V) : Regular I U (Φ ∘ f) :=
  ⟨hf.interval,hf.nonempty,hf.openSpace,comp_word hf ho hΦ hm⟩

end Curvature.Parameter
