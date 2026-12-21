import Curvature.Introduction.End.Weights
import Curvature.Weighted.Classes

/-!
# Continuity of the two weighted exterior classes

Definition 137.4 (`st:main:admissible`). Compute differences in the
Hilbert space of actual a.e. classes. The spatial formula is valid
without extending the fields through the unit sphere.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial
open Weighted
open Sobolev (axis)

local notation "A" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "U" => exterior 1

variable {f g : X → A} {m : ℕ} {δ : ℝ}

/-- The sum over classical Cartesian partials, with each multi-index
occurring once. -/
def endSquare (m : ℕ) (δ : ℝ) (f : X → A) : ℝ≥0∞ :=
  ∑ α : JetIndex m, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * exponent δ α.val) *
    ∑ i : Fin 3, ∑ j : Fin 3, |Mixed.derivs axis α.val (fun y => f y (i,j)) x| ^ 2) ∂vol U

theorem mem_end_iff (hf : ContDiffOn ℝ ∞ f U) :
    MemWeighted U m δ f ↔ endSquare m δ f < ⊤ := by
  have hs : ContDiffOn ℝ m f U := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  rw [MemWeighted,and_iff_right (classical_localSobolev hs),weightedNorm,
    ENNReal.rpow_lt_top_iff_of_pos (by positivity),end_normSq hf]
  rfl

/-- Spatial partials of a difference in the open exterior. -/
theorem end_partial_sub (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U) (α : Index) :
    EqOn (Mixed.derivs axis α (f - g)) (Mixed.derivs axis α f - Mixed.derivs axis α g) U := by
  induction α using Mixed.index_induction with
  | base => simp only [Mixed.derivs_zero]; exact fun _ _ => rfl
  | step α i ih =>
    intro x hx
    have hu := (exterior 1).isOpen
    have hn := hu.mem_nhds hx
    have hdf := ((Mixed.smooth_derivs axis sf hu α).contDiffAt hn).differentiableAt (by simp)
    have hdg := ((Mixed.smooth_derivs axis sg hu α).contDiffAt hn).differentiableAt (by simp)
    have sd : ContDiffOn ℝ ∞ (f - g) U := sf.sub sg
    rw [Mixed.derivs_step axis sd hu α i hx,(ih.eventuallyEq_of_mem hn).fderiv_eq,
      fderiv_sub hdf hdg,Pi.sub_apply,Mixed.derivs_step axis sf hu α i hx,
      Mixed.derivs_step axis sg hu α i hx]
    rfl

theorem end_difference (hf : MemWeighted U m δ f) (hg : MemWeighted U m δ g) :
    Hs.repr (hf.toHs ℝ - hg.toHs ℝ) =ᵐ[vol U] f - g := by
  let u := hf.toHs ℝ
  let v := hg.toHs ℝ
  refine EventuallyEq.trans ?_ ((hf.repr_toHs ℝ).sub (hg.repr_toHs ℝ))
  filter_upwards [Lp.coeFn_sub (u.val (zeroIndex m)) (v.val (zeroIndex m))] with x hx
  change _ • (u.val (zeroIndex m) - v.val (zeroIndex m)) x = _
  rw [hx,Pi.sub_apply,smul_sub]
  rfl

/-- The squared distance of the two classes can be read using only
the spatial derivatives of the difference of smooth representatives. -/
theorem end_dist_sq (hf : MemWeighted U m δ f) (hg : MemWeighted U m δ g)
    (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U) :
    ENNReal.ofReal (dist (hf.toHs ℝ) (hg.toHs ℝ) ^ 2) = endSquare m δ (f - g) := by
  rw [dist_eq_norm,Hs.norm_sq,← weightedNorm_sq,
    (Hs.localSobolev _).norm_congr (end_difference hf hg),weightedNorm_sq]
  exact end_normSq (f := f - g) (sf.sub sg) m δ

/-- A criterion on an arbitrary parameter space. In particular it works
at attained time faces and on a singleton. -/
theorem continuous_end_iff {T : Type*} [TopologicalSpace T] {F : T → X → A}
    (hF : ∀ s, MemWeighted U m δ (F s)) (hs : ∀ s, ContDiffOn ℝ ∞ (F s) U) :
    Continuous (fun s => (hF s).toHs ℝ) ↔
      ∀ s, Tendsto (fun r => endSquare m δ (F r - F s)) (𝓝 s) (𝓝 0) := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun s => ?_
  simp_rw [← fun r => end_dist_sq (hF r) (hF s) (hs r) (hs s)]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  constructor
  · intro ht
    simpa using ENNReal.tendsto_ofReal (ht.pow 2)
  · intro ht
    have H := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).sqrt
    simpa only [Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq dist_nonneg,ENNReal.toReal_zero,Real.sqrt_zero] using H

end Curvature.Initial
