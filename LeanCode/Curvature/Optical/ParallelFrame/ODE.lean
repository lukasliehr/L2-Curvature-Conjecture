import Curvature.Calculus.ParameterODE.Rescale
import Curvature.Sharp.Frame.Time.Basic

/-!
# Parallel propagation on the closed parameter strip

Lemma 72.8 (`st:fd096-1:frame-evolution`). Solve the equation on
endomorphisms with constant initial value, then apply the propagator
to the prescribed smooth columns. Metric compatibility propagates
the Gram matrix and gives a basis without choosing new columns.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Heat.Plane (Comparable Mat)
open ParameterODE

def strip (s : ℝ) : Set (ℝ × X) := Icc 0 s ×ˢ univ

def matrix (e : ℝ → X → Basis₂) (z : ℝ × X) : Mat :=
  Tensor.transition (e z.1 z.2) basis

def vectorDt (s : ℝ) (A : ℝ × X → X →L[ℝ] X) (v : ℝ × X → X) (z : ℝ × X) : X :=
  derivWithin (fun t => v (t,z.2)) (Icc 0 s) z.1 + A z (v z)

variable {s Λ : ℝ} {P : ℝ → Comparable Λ} {A : ℝ × X → X →L[ℝ] X}
    {e₀ : X → Basis₂} {e : ℝ → X → Basis₂}

structure Evolution (s : ℝ) (P : ℝ → Comparable Λ) (A : ℝ × X → X →L[ℝ] X)
    (e₀ : X → Basis₂) (e : ℝ → X → Basis₂) : Prop where
  duration : 0 < s
  connection : ContDiffOn ℝ ∞ A (strip s)
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (strip s)
  initial : ∀ x, e 0 x = e₀ x
  derivative : ∀ t ∈ Icc 0 s, ∀ x i, HasDerivWithinAt (fun r => e r x i)
    (-(A (t,x) (e t x i))) (Icc 0 s) t
  ortho : ∀ t ∈ Icc 0 s, ∀ x i j,
    (P t).g x (e t x i) (e t x j) = if i = j then 1 else 0

def coefficient (A : ℝ × X → X →L[ℝ] X) (z : ℝ × X) :=
  ContinuousLinearMap.compL ℝ X X X (-A z)

def propagate (hs : 0 < s) (A : ℝ × X → X →L[ℝ] X) (z : ℝ × X) : X →L[ℝ] X :=
  solve hs.le (fun t => coefficient A (t,z.2)) 1 z.1

set_option backward.isDefEq.respectTransparency false in
theorem coefficient_smooth (hc : ContDiffOn ℝ ∞ A (strip s)) :
    ContDiffOn ℝ ∞ (coefficient A) (strip s) := by
  let L : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) →L[ℝ] X →L[ℝ] X := ContinuousLinearMap.compL ℝ X X X
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := X →L[ℝ] X) (F := (X →L[ℝ] X) →L[ℝ] X →L[ℝ] X) L
  exact hL.comp_contDiffOn hc.neg

theorem propagate_smooth (hs : 0 < s) (hc : ContDiffOn ℝ ∞ A (strip s)) :
    ContDiffOn ℝ ∞ (propagate hs A) (strip s) :=
  solve_smooth hs isOpen_univ (coefficient_smooth hc) 1

theorem propagate_zero (hs : 0 < s) (A : ℝ × X → X →L[ℝ] X) (x v : X) :
    propagate hs A (0,x) v = v := by
  rw [propagate,solve_initial]
  rfl

theorem propagate_derivative (hs : 0 < s) (hc : ContDiffOn ℝ ∞ A (strip s))
    {t : ℝ} (ht : t ∈ Icc 0 s) (x v : X) :
    HasDerivWithinAt (fun r => propagate hs A (r,x) v)
      (-(A (t,x) (propagate hs A (t,x) v))) (Icc 0 s) t := by
  have hd := solve_derivative hs.le
    (time_continuous (coefficient_smooth hc).continuousOn (mem_univ x)) 1 t ht
  exact (ContinuousLinearMap.apply ℝ X v : (X →L[ℝ] X) →L[ℝ] X).hasFDerivAt.comp_hasDerivWithinAt
    t hd

theorem gram_constant (hs : 0 < s)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × X => (P z.1).g z.2) (strip s))
    (hγ : ∀ t ∈ Icc 0 s, ∀ x v w,
      HasDerivWithinAt (fun r => (P r).g x v w)
        ((P t).g x (A (t,x) v) w + (P t).g x v (A (t,x) w)) (Icc 0 s) t)
    {x : X} {v w : ℝ → X}
    (hv : ∀ t ∈ Icc 0 s, HasDerivWithinAt v (-(A (t,x) (v t))) (Icc 0 s) t)
    (hw : ∀ t ∈ Icc 0 s, HasDerivWithinAt w (-(A (t,x) (w t))) (Icc 0 s) t)
    {t : ℝ} (ht : t ∈ Icc 0 s) :
    (P t).g x (v t) (w t) = (P 0).g x (v 0) (w 0) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 s) :
      HasDerivWithinAt (fun u => (P u).g x (v u) (w u)) 0 (Icc 0 s) r := by
    have hh : ContDiffOn ℝ ∞ (fun u => (P u).g x) (Icc 0 s) :=
      hg.comp (f := fun u => (u,x)) (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ hu => ⟨hu,mem_univ _⟩)
    have dh := (hh.differentiableOn (by simp) r hr).hasDerivWithinAt
    have h₀ := (dh.clm_apply (hasDerivWithinAt_const r (Icc 0 s) (v r))).clm_apply
      (hasDerivWithinAt_const r (Icc 0 s) (w r))
    simp only [map_zero,add_zero] at h₀
    have hu := uniqueDiffOn_Icc hs _ hr
    have he := (h₀.derivWithin hu).symm.trans ((hγ r hr x (v r) (w r)).derivWithin hu)
    have h := (dh.clm_apply (hv r hr)).clm_apply (hw r hr)
    convert! h using 1
    simp only [add_apply,map_neg,neg_apply,he]
    abel
  have hh := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hd (C := 0) (fun _ _ => by simp) (left_mem_Icc.mpr hs.le) ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hh))

theorem exists_evolution (hs : 0 < s) (hc : ContDiffOn ℝ ∞ A (strip s))
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × X => (P z.1).g z.2) (strip s))
    (hγ : ∀ t ∈ Icc 0 s, ∀ x v w,
      HasDerivWithinAt (fun r => (P r).g x v w)
        ((P t).g x (A (t,x) v) w + (P t).g x v (A (t,x) w)) (Icc 0 s) t)
    (he : ∀ i, ContDiff ℝ ∞ (fun x => e₀ x i))
    (ho : ∀ x i j, (P 0).g x (e₀ x i) (e₀ x j) = if i = j then 1 else 0) :
    ∃ e, Evolution s P A e₀ e := by
  let v (t : ℝ) (x : X) (i : Fin 2) := propagate hs A (t,x) (e₀ x i)
  have hv (t) (ht : t ∈ Icc 0 s) (x) (i) :
      HasDerivWithinAt (fun r => v r x i) (-(A (t,x) (v t x i))) (Icc 0 s) t :=
    propagate_derivative hs hc ht x _
  have h₀ (x i) : v 0 x i = e₀ x i := propagate_zero hs _ _ _
  have hgram (t) (ht : t ∈ Icc 0 s) (x) (i j) :
      (P t).g x (v t x i) (v t x j) = if i = j then 1 else 0 := by
    rw [gram_constant hs hg hγ (x := x) (v := fun r => v r x i) (w := fun r => v r x j)
      (fun r hr => hv r hr _ _) (fun r hr => hv r hr _ _) ht,h₀,h₀,ho]
  have hi (t) (ht : t ∈ Icc 0 s) (x) : LinearIndependent ℝ (v t x) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have h := congrArg ((P t).g x (v t x i)) hf
    fin_cases i <;> simpa [map_sum,map_smul,hgram t ht] using h
  let f (t : ℝ) (x : X) : Basis₂ := if h : t ∈ Icc 0 s then
    basisOfLinearIndependentOfCardEqFinrank (hi t h x) finrank_euclideanSpace.symm else e₀ x
  have hf (t) (ht : t ∈ Icc 0 s) (x i) : f t x i = v t x i := by
    rw [show f t x = _ from dif_pos ht]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i
  refine ⟨f,hs,hc,?_,?_,?_,?_⟩
  · intro i
    exact ((propagate_smooth hs hc).clm_apply ((he i).comp_contDiffOn contDiffOn_snd)).congr
      fun _ hz => hf _ hz.1 _ _
  · intro x
    exact DFunLike.ext _ _ fun i => (hf _ (left_mem_Icc.mpr hs.le) x i).trans (h₀ _ _)
  · intro t ht x i
    rw [hf t ht]
    exact (hv t ht x i).congr (fun _ hr => hf _ hr _ _) (hf _ ht _ _)
  · intro t ht x i j
    rw [hf t ht,hf t ht,hgram t ht]

end Curvature.Optical.ParallelFrame
