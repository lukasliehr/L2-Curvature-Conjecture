import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Recover a Fréchet derivative from continuous partials

Lemma 29.6 (`st:fm031-1:partials`). We take derivatives of sections of
a total representative, using only points in the open set.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiffOn_of_continuous_derivative {f : E → G} {D : E → E →L[ℝ] G} {U : Set E}
    (ho : IsOpen U) (hd : ∀ x ∈ U, HasFDerivAt f (D x) x) (hc : ContinuousOn D U) :
    ContDiffOn ℝ 1 f U := by
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hc.congr fun x hx => (hd x hx).fderiv)⟩

/-- The derivative acts by addition of the two partial differentials. -/
theorem continuous_partials {U : Set (E × F)} {f : E × F → G}
    {A : E × F → E →L[ℝ] G} {B : E × F → F →L[ℝ] G}
    (ho : IsOpen U) (ha : ContinuousOn A U) (hb : ContinuousOn B U)
    (h₁ : ∀ p ∈ U, HasFDerivAt (fun x => f (x, p.2)) (A p) p.1)
    (h₂ : ∀ p ∈ U, HasFDerivAt (fun y => f (p.1, y)) (B p) p.2) :
    ContDiffOn ℝ 1 f U ∧ ∀ p ∈ U, HasFDerivAt f ((A p).coprod (B p)) p := by
  have hd (p) (hp : p ∈ U) : HasFDerivAt f ((A p).coprod (B p)) p :=
    (hasStrictFDerivAt_uncurry_coprod (f := Function.curry f)
      (f₁ := Function.curry A) (f₂ := Function.curry B) (u := p)
      ((ho.eventually_mem hp).mono h₁) ((ho.eventually_mem hp).mono h₂)
      (ha.continuousAt (ho.mem_nhds hp)) (hb.continuousAt (ho.mem_nhds hp))).hasFDerivAt
  exact ⟨contDiffOn_of_continuous_derivative ho hd (ha.continuousLinearMapCoprod hb), hd⟩

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

private def coordMap (s : Finset (Fin n)) (A : Fin n → V → G) (x : V) : V →L[ℝ] G :=
  ∑ j ∈ s, (EuclideanSpace.proj j).smulRight (A j x)

private theorem coordMap_apply (s : Finset (Fin n)) (A : Fin n → V → G) (x v : V) :
    coordMap s A x v = ∑ j ∈ s, v j • A j x := by
  simp only [coordMap, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem coordMap_cont (s : Finset (Fin n)) {A : Fin n → V → G} {U : Set V}
    (ha : ∀ j, ContinuousOn (A j) U) : ContinuousOn (coordMap s A) U := by
  unfold coordMap
  refine continuousOn_finsetSum s (f := fun j x => (EuclideanSpace.proj j).smulRight (A j x))
    fun j _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ V G) (EuclideanSpace.proj j)).continuous.comp_continuousOn
    (ha j)

/-- Add one varying coordinate via the product result. Keeping the original
domain for the increments avoids reindexing all remaining coordinates. -/
private theorem derivative_sum_directions {U : Set V} {f : V → G} {A : Fin n → V → G}
    (ho : IsOpen U) (ha : ∀ i, ContinuousOn (A i) U)
    (hd : ∀ i x, x ∈ U →
      HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) (A i x) 0)
    (s : Finset (Fin n)) (x v : V) (h : x + (∑ j ∈ s, v j • EuclideanSpace.single j 1) ∈ U) :
    HasFDerivAt (fun w : V => f (x + ∑ j ∈ s, w j • EuclideanSpace.single j 1))
      (coordMap s A (x + ∑ j ∈ s, v j • EuclideanSpace.single j 1)) v := by
  induction s using Finset.induction_on generalizing x v with
  | empty => simp only [Finset.sum_empty, add_zero, coordMap]; exact hasFDerivAt_const _ _
  | @insert i s hi ih =>
    let e : V := EuclideanSpace.single i 1
    let shift : V × ℝ → V := fun p => x + p.2 • e + ∑ j ∈ s, p.1 j • EuclideanSpace.single j 1
    have hc : Continuous shift := by unfold shift; fun_prop
    let O := shift ⁻¹' U
    let a (p : V × ℝ) := coordMap s A (shift p)
    let b (p : V × ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (A i (shift p))
    have hac : ContinuousOn a O :=
      (coordMap_cont s ha).comp hc.continuousOn (fun _ hx => hx)
    have hbc : ContinuousOn b O :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ G) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
        ((ha i).comp hc.continuousOn (fun _ hx => hx))
    have hw (p : V × ℝ) (hp : p ∈ O) :
        HasFDerivAt (fun w => f (shift (w, p.2))) (a p) p.1 :=
      ih (x + p.2 • e) p.1 hp
    have ht (p : V × ℝ) (hp : p ∈ O) :
        HasFDerivAt (fun t => f (shift (p.1, t))) (b p) p.2 := by
      have hh := hd i (shift p) hp
      have h' : HasDerivAt (fun t : ℝ => f (shift p + t • e)) (A i (shift p)) (p.2 - p.2) :=
        by rw [sub_self]; exact hh
      have h'' := h'.comp_sub_const p.2 p.2
      have he (t : ℝ) : shift p + (t - p.2) • e = shift (p.1, t) := by
        unfold shift
        dsimp only
        rw [sub_smul]
        abel
      simp only [he] at h''
      exact h''
    have hp : (v, v i) ∈ O := by
      simpa only [O, mem_preimage, shift, e, Finset.sum_insert hi, add_assoc] using h
    let L : V →L[ℝ] V × ℝ := (ContinuousLinearMap.id ℝ V).prod (EuclideanSpace.proj i)
    have H := (continuous_partials (f := f ∘ shift) (ho.preimage hc) hac hbc hw ht).2 (v, v i) hp
    have hcomp := H.comp v L.hasFDerivAt
    have he (w : V) : x + (∑ j ∈ insert i s, w j • EuclideanSpace.single j 1) = shift (L w) := by
      rw [Finset.sum_insert hi, ← add_assoc]
      rfl
    simp_rw [he]
    convert! hcomp using 1
    ext w
    change coordMap (insert i s) A (shift (L v)) w =
      coordMap s A (shift (L v)) w + w i • A i (shift (L v))
    rw [coordMap_apply, coordMap_apply, Finset.sum_insert hi, add_comm]

/-- Continuous first coordinate partials suffice, including dimension zero. -/
theorem coordinate_partials {U : Set V} {f : V → G} {A : Fin n → V → G}
    (ho : IsOpen U) (ha : ∀ i, ContinuousOn (A i) U)
    (hd : ∀ i x, x ∈ U →
      HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) (A i x) 0) :
    ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∀ v, fderiv ℝ f x v = ∑ j, v j • A j x := by
  have he (x : V) : (∑ j, x j • EuclideanSpace.single j 1) = x := by
    ext j
    simp [Pi.single_apply]
  have h (x) (hx : x ∈ U) : HasFDerivAt f (coordMap Finset.univ A x) x := by
    simpa only [he, zero_add] using
      derivative_sum_directions ho ha hd Finset.univ 0 x (by rwa [he, zero_add])
  exact ⟨contDiffOn_of_continuous_derivative ho h (coordMap_cont _ ha), fun x hx v => by
    rw [(h x hx).fderiv, coordMap_apply]⟩

end Curvature.Optical
