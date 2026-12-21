import Curvature.Weighted.WeakCalculus.Classical

/-!
# Weighted exterior norms in Cartesian components

For `def:af-data`, expand the weighted norms on the full open end.
A smooth representative on that end is sufficient, with no regularity
or measurability required of its values on the closed unit ball.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Initial

open Weighted
open Sobolev (axis)

local notation "A" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "U" => exterior 1

variable {f : X → A}

private theorem smooth_entry (hf : ContDiffOn ℝ ∞ f U) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => f x (i,j)) U :=
  (EuclideanSpace.proj (i,j) : A →L[ℝ] ℝ).contDiff.comp_contDiffOn hf

/-- On the open end classical differentiation commutes with the Cartesian
projections, including for the empty multi-index. -/
theorem end_partial_entry (hf : ContDiffOn ℝ ∞ f U) (α : Index) (i j : Fin 3) :
    EqOn (Mixed.derivs axis α (fun y => f y (i,j)))
      (fun x => Mixed.derivs axis α f x (i,j)) U := by
  induction α using Mixed.index_induction with
  | base => simp only [Mixed.derivs_zero]; exact fun _ _ => rfl
  | step α k ih =>
    intro x hx
    let L : A →L[ℝ] ℝ := EuclideanSpace.proj (i,j)
    have hn := (exterior 1).isOpen.mem_nhds hx
    have he : Mixed.derivs axis α (fun y => f y (i,j)) =ᶠ[𝓝 x] L ∘ Mixed.derivs axis α f :=
      ih.eventuallyEq_of_mem hn
    have hd := ((Mixed.smooth_derivs axis hf (exterior 1).isOpen α).contDiffAt hn).differentiableAt
      (by simp)
    dsimp only
    rw [Mixed.derivs_step axis (smooth_entry hf i j) (exterior 1).isOpen α k hx,
      Mixed.derivs_step axis hf (exterior 1).isOpen α k hx, he.fderiv_eq,
      (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl

theorem end_integrand_continuous (hf : ContDiffOn ℝ ∞ f U) (α : Index) (p : ℝ) :
    ContinuousOn (fun x => weight x ^ p *
      ∑ i : Fin 3, ∑ j : Fin 3, |Mixed.derivs axis α (fun y => f y (i,j)) x| ^ 2) U := by
  have hw : Continuous (fun x => weight x ^ p) :=
    (weight_smooth.rpow_const_of_ne fun x => (weight_pos x).ne').continuous
  exact hw.continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ =>
      (Mixed.smooth_derivs axis (smooth_entry hf i j) (exterior 1).isOpen α).continuousOn.abs.pow 2)

/-- The extended-valued integrands are Borel on the exterior subtype. -/
theorem end_integrand_measurable (hf : ContDiffOn ℝ ∞ f U) (α : Index) (p : ℝ) :
    Measurable (fun x : U => ENNReal.ofReal (weight x ^ p *
      ∑ i : Fin 3, ∑ j : Fin 3, |Mixed.derivs axis α (fun y => f y (i,j)) x| ^ 2)) :=
  (continuousOn_iff_continuous_restrict.mp
    (end_integrand_continuous hf α p)).measurable.ennreal_ofReal

/-- The squared norm is the sum of the weighted component integrals,
even if it is infinite. Each multi-index occurs once. -/
theorem end_normSq (hf : ContDiffOn ℝ ∞ f U) (s : ℕ) (δ : ℝ) :
    normSq U s δ f =
      ∑ α : JetIndex s, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * exponent δ α.val) *
        ∑ i : Fin 3, ∑ j : Fin 3,
          |Mixed.derivs axis α.val (fun y => f y (i,j)) x| ^ 2) ∂vol U := by
  rw [normSq_eq_integral]
  refine Finset.sum_congr rfl fun α _ => lintegral_congr_ae ?_
  have hs : ContDiffOn ℝ s f U := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  filter_upwards [ae_restrict_mem (exterior 1).isOpen.measurableSet,
    derivative_classical hs (mem_indices.mp α.property)] with x hx he
  rw [he, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (weight_pos x).le _),
    PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, end_partial_entry hf α.val _ _ hx]

private theorem end_weight_iff (hf : ContDiffOn ℝ ∞ f U) (s : ℕ) (δ : ℝ) :
    MemWeighted U s δ f ↔
      (∑ α : JetIndex s, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * exponent δ α.val) *
        ∑ i : Fin 3, ∑ j : Fin 3,
          |Mixed.derivs axis α.val (fun y => f y (i,j)) x| ^ 2) ∂vol U) < ⊤ := by
  have hs : ContDiffOn ℝ s f U := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  rw [MemWeighted, and_iff_right (classical_localSobolev hs), weightedNorm,
    ENNReal.rpow_lt_top_iff_of_pos (by positivity), end_normSq hf]

theorem metric_weight_iff (hf : ContDiffOn ℝ ∞ f U) :
    MemWeighted U 2 (-1/2) f ↔
      (∑ α : JetIndex 2, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * ((degree α.val : ℝ) - 1)) *
        ∑ i : Fin 3, ∑ j : Fin 3,
          |Mixed.derivs axis α.val (fun y => f y (i,j)) x| ^ 2) ∂vol U) < ⊤ := by
  have he (α : Index) : exponent (-1/2) α = (degree α : ℝ) - 1 := by unfold exponent; ring
  simpa only [he] using end_weight_iff hf 2 (-1/2)

theorem second_weight_iff (hf : ContDiffOn ℝ ∞ f U) :
    MemWeighted U 1 (-3/2) f ↔
      (∑ α : JetIndex 1, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * (degree α.val : ℝ)) *
        ∑ i : Fin 3, ∑ j : Fin 3,
          |Mixed.derivs axis α.val (fun y => f y (i,j)) x| ^ 2) ∂vol U) < ⊤ := by
  have he (α : Index) : exponent (-3/2) α = (degree α : ℝ) := by unfold exponent; ring
  simpa only [he] using end_weight_iff hf 1 (-3/2)

end Curvature.Initial
