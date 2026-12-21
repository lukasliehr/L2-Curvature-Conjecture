import Curvature.Parabolic.Coefficients.Compact

/-!
# Five-component spatial slices of the graph coefficients

Retaining only the zero time order in the six-coordinate sum
controls the full substitution seminorm at every time in [0,1].
Packing the matrix and scalar together costs no factor.
-/

open Filter Set Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Composition (X Z smooth_word word_linear)
open Sobolev (directional)

abbrev Five := (Fin 2 × Fin 2) ⊕ Unit

def pack : Mat × ℝ →L[ℝ] EuclideanSpace ℝ Five :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Five => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Sum.elim
      (fun j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ Mat ℝ))
      (fun _ => ContinuousLinearMap.snd ℝ Mat ℝ) i)

theorem pack_left (p : Mat × ℝ) (i : Fin 2 × Fin 2) : pack p (.inl i) = p.1 i := rfl
theorem pack_right (p : Mat × ℝ) : pack p (.inr ()) = p.2 := rfl

theorem pack_sq (p : Mat × ℝ) : ‖pack p‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  simp only [pack_left,Fintype.sum_unique]
  rfl

theorem pack_le (p : Mat × ℝ) : ‖pack p‖ₑ ≤ ‖p.1‖ₑ + ‖p.2‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (by positivity)
  rw [pack_sq,add_sq]
  linarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]

def slice (a : Domain → Mat) (b : Domain → ℝ) (t : ℝ) (w : X × Z) := pack (a (t,w),b (t,w))

theorem word_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain → E} (hf : ContDiff ℝ ∞ f) (t : ℝ) (l : List (X × Z)) :
    directional l (fun w => f (t,w)) =
      fun w => directional (l.map fun v => ((0:ℝ),v)) f (t,w) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext w
    have hd := ((smooth_word hf (l.map fun u => ((0:ℝ),u))).differentiable (by simp) (t,w)).hasFDerivAt
    rw [directional,ih]
    exact DFunLike.congr_fun
      (hd.comp w ((hasFDerivAt_const (𝕜 := ℝ) t w).prodMk (hasFDerivAt_id w))).fderiv v

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r : ℝ}

theorem Data.slice_word (h : Data a b y₀ r) (t : ℝ) (l : List (X × Z)) (w : X × Z) :
    directional l (slice a b t) w =
      pack (directional (l.map fun v => ((0:ℝ),v)) a (t,w),
        directional (l.map fun v => ((0:ℝ),v)) b (t,w)) := by
  let f := fun u : X × Z => (a (t,u),b (t,u))
  have hs : ContDiff ℝ ∞ f := (h.smooth_a.prodMk h.smooth_b).comp (contDiff_const.prodMk contDiff_id)
  change directional l (pack ∘ f) w = _
  rw [word_linear hs,Function.comp_apply,← congrFun (word_slice h.smooth_a t l) w,
    ← congrFun (word_slice h.smooth_b t l) w]
  exact congrArg pack (Prod.ext (congrFun (word_linear hs (ContinuousLinearMap.fst ℝ Mat ℝ) l) w).symm
    (congrFun (word_linear hs (ContinuousLinearMap.snd ℝ Mat ℝ) l) w).symm)

theorem Data.slice_le (h : Data a b y₀ r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ρ : ℝ) :
    Composition.Γ (slice a b t) 5 ρ ≤ Γ a b ρ := by
  unfold Composition.Γ Γ
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (show 0 ∈ Finset.range 6 by decide))
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => le_iSup₂_of_le t ht ?_
  refine iSup_mono fun y => iSup_mono fun z => iSup_mono fun _ => ?_
  rw [h.slice_word]
  exact pack_le _

end Curvature.Parabolic.Coefficients
