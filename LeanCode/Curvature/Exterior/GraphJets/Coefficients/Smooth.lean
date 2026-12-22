import Curvature.Exterior.GraphJets.Coefficients.Basic

/-!
# Smoothness and uniform bounds for the graph coefficients

For `st:fd094-1:graph-jets`, work on the open set where the spacetime
form and induced metric are both invertible. Compactness bounds the
derivatives of the source as a linear functional of the first jet.
The bound thus requires no choice of a particular first jet.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.GraphJets.Coefficients

open Einstein (X Mat)
open GraphBounds (induced tangent)
open RicciCoordinates (form coord)

set_option synthInstance.maxSize 3072

private theorem form_smooth : ContDiff ℝ ∞ (fun P : State => form P.1) := by
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [RicciCoordinates.form_apply]
  exact ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
    ((coord i k).contDiff.comp contDiff_fst).mul contDiff_const

private theorem tangent_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun P : State => tangent P.2 i) :=
  contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).smul
    contDiff_const)

theorem induced_smooth : ContDiff ℝ ∞ (fun P : State => induced P.1 P.2) := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact L.contDiff.comp (f := fun P : State => fun i k =>
    form P.1 (tangent P.2 i) (tangent P.2 k))
    (contDiff_pi.mpr fun i => contDiff_pi.mpr fun k =>
      (form_smooth.clm_apply (tangent_smooth i)).clm_apply (tangent_smooth k))

theorem U_open : IsOpen U :=
  ((isOpen_det_ne_zero (Fin 4)).preimage continuous_fst).inter
    ((isOpen_det_ne_zero (Fin 3)).preimage induced_smooth.continuous)

theorem A_smooth : ContDiffOn ℝ ∞ A U :=
  MatrixBounds.smooth_inverse induced_smooth.contDiffOn fun _ h => h.2

private theorem inverse_form_smooth :
    ContDiffOn ℝ ∞ (fun P : State => (form P.1).inverse) U := by
  refine U_open.contDiffOn_iff.mpr fun P hP => ?_
  have hi : (form P.1).IsInvertible := RicciCoordinates.form_invertible hP.1
  exact hi.contDiffAt_map_inverse.comp P form_smooth.contDiffAt

private theorem symbol_smooth (Q : Jet) (i k : Fin 3) :
    ContDiffOn ℝ ∞ (fun P : State => θ P.2 ((form P.1).inverse
      (Chart.koszul Q (tangent P.2 i) (tangent P.2 k)))) U := by
  have hv := inverse_form_smooth.clm_apply
    (((Chart.koszul Q).contDiff.comp_contDiffOn (tangent_smooth i).contDiffOn).clm_apply
      (tangent_smooth k).contDiffOn)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hv).sub
    (contDiffOn_snd.inner ℝ (Einstein.CanonicalData.spatialOut.contDiff.comp_contDiffOn hv))

set_option backward.isDefEq.respectTransparency false in
theorem J_smooth : ContDiffOn ℝ ∞ J U := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := Jet) (F := ℝ) (f := J) (s := U)
    (n := ∞)).mpr fun Q => ?_
  simp only [J_apply]
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
    ((coord i k).contDiff.comp_contDiffOn A_smooth).mul (symbol_smooth Q i k)).neg

private theorem continuous_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : State → E} (h : ContDiffOn ℝ ∞ F U) (k : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ k F) K := fun _ hP =>
  ((h.contDiffAt (U_open.mem_nhds (K_subset hP))).continuousAt_iteratedFDeriv
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).continuousWithinAt

/-- A numerical bound through a fixed order, chosen before any graph. -/
theorem jet_bounds (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ q, ∀ P ∈ K,
      ‖iteratedFDeriv ℝ k A P‖ ≤ C ∧ ‖iteratedFDeriv ℝ k J P‖ ≤ C := by
  choose B hB using fun k => K_compact.exists_bound_of_continuousOn
    ((continuous_jet A_smooth k).prodMk (continuous_jet J_smooth k))
  refine ⟨1 + ∑ k ∈ Finset.range (q+1), |B k|,by positivity,?_⟩
  intro k hk P hP
  have h := hB k P hP
  rw [Prod.norm_def,max_le_iff] at h
  have hb : B k ≤ 1 + ∑ i ∈ Finset.range (q+1), |B i| :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |B i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left zero_le_one))
  exact ⟨h.1.trans hb,h.2.trans hb⟩

end Curvature.Exterior.GraphJets.Coefficients
