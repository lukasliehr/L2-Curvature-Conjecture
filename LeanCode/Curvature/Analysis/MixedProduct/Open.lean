import Curvature.Analysis.MixedProduct.Indices

/-!
# Mixed product rule on open sets

Analytic induction for Lemma 18.3 (`st:fm020-1:mixed-product`).
The product may be any continuous real bilinear map. The directions
can be any fixed coordinate family and need not be independent.
-/

open Set Curvature.Sobolev
open scoped ContDiff

noncomputable section

namespace Curvature.Mixed

variable {V E F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d : ℕ} {U : Set V} {x : V}
    {f : V → E} {g : V → F}

/-- Apply the coordinates in the order of `word α`, outermost first. -/
def derivs (D : Fin d → V) (α : MultiIndex d) (f : V → E) : V → E :=
  directional ((word α).map D) f

@[simp] theorem derivs_zero (D : Fin d → V) (f : V → E) : derivs D 0 f = f := by
  have hw : word (0 : MultiIndex d) = [] := by
    apply List.length_eq_zero_iff.mp
    simp [word, List.length_flatMap]
  rw [derivs, hw, List.map_nil, directional]

/-- Compatibility with the Euclidean coordinate convention of Section 4. -/
theorem derivs_axis (α : MultiIndex d) (f : Domain d → E) :
    derivs axis α f = directional (coordinateDirections α) f := by
  simp only [derivs, word, axis, List.map_flatMap, List.map_replicate, coordinateDirections]

theorem smooth_product (B : E →L[ℝ] F →L[ℝ] G) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun y => B (f y) (g y)) U :=
  (B.contDiff.comp_contDiffOn hf).clm_apply hg

theorem smooth_derivs (D : Fin d → V) (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (α : MultiIndex d) : ContDiffOn ℝ ∞ (derivs D α f) U := by
  unfold derivs
  induction (word α).map D with
  | nil => exact hf
  | cons v l ih =>
    rw [directional]
    exact (ih.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

/-- Commutation lets us realize an extra occurrence of an index by
one outer differentiation, even if it is in the middle of the list. -/
theorem derivs_step (D : Fin d → V) (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (α : MultiIndex d) (i : Fin d) (hx : x ∈ U) :
    derivs D (α + unitIndex i) f x = fderiv ℝ (derivs D α f) x (D i) := by
  let l := (word (α + unitIndex i)).map D
  have hh : ContDiffOn ℝ l.length f U :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  exact directional_perm hU hh le_rfl ((word_add_perm α i).map D) hx

private theorem product_term (B : E →L[ℝ] F →L[ℝ] G) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (c : ℕ) (v : V) :
    fderiv ℝ (fun y => c • B (f y) (g y)) x v =
      c • (B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x)) := by
  have h := (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).const_smul c
  exact congrArg (fun A : V →L[ℝ] G => A v) h.fderiv

/-- **Lemma 18.3** (`st:fm020-1:mixed-product`), open domain.
Every term uses the same fixed directions and the actual multi-index
coefficient, acting by the canonical natural-number scalar action. -/
theorem product_open (B : E →L[ℝ] F →L[ℝ] G) (D : Fin d → V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (α : MultiIndex d) :
    EqOn (derivs D α (fun y => B (f y) (g y)))
      (fun x => ∑ β ∈ subindices α, binomial α β • B (derivs D β f x) (derivs D (α - β) g x)) U := by
  induction α using index_induction with
  | base => simp [show (0 : MultiIndex d) - 0 = 0 from funext fun _ => rfl]; exact fun _ _ => rfl
  | step α i ih =>
    intro x hx
    have hu := hU.mem_nhds hx
    have hdf (β : MultiIndex d) : DifferentiableAt ℝ (derivs D β f) x :=
      ((smooth_derivs D hf hU β).contDiffAt hu).differentiableAt (by simp)
    have hdg (β : MultiIndex d) : DifferentiableAt ℝ (derivs D β g) x :=
      ((smooth_derivs D hg hU β).contDiffAt hu).differentiableAt (by simp)
    let T (β : MultiIndex d) (y : V) :=
      binomial α β • B (derivs D β f y) (derivs D (α - β) g y)
    have ht (β : MultiIndex d) (_ : β ∈ subindices α) : DifferentiableAt ℝ (T β) x :=
      ((B.hasFDerivAt_of_bilinear (hdf β).hasFDerivAt (hdg (α - β)).hasFDerivAt).const_smul
        (binomial α β)).differentiableAt
    dsimp only
    rw [derivs_step D (smooth_product B hf hg) hU α i hx,
      (ih.eventuallyEq_of_mem hu).fderiv_eq, fderiv_fun_sum ht, sum_apply,
      sum_binomial_step α i (fun β γ => B (derivs D β f x) (derivs D γ g x))]
    refine Finset.sum_congr rfl fun β _ => ?_
    unfold T
    rw [product_term B (hdf β) (hdg (α - β)), derivs_step D hf hU β i hx,
      derivs_step D hg hU (α - β) i hx]

end Curvature.Mixed
