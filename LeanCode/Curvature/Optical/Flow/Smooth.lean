import Curvature.Optical.Flow.Local
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Spatial regularity of jointly smooth vector fields

For Corollary 29.17, `st:optical:parameter-flow`, the augmented vector field
is smooth on an open set. Restrict its derivatives to spatial directions
to obtain exactly the hypotheses of the maximal flow lemma.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff

namespace Curvature.Optical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (ℝ × E)} {G : ℝ × E → F} {V : ℝ × E → E}

private theorem smooth_slice_derivative (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {p : ℝ × E} (hp : p ∈ U) :
    HasFDerivAt (fun x => G (p.1, x))
      ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
  ((hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)

theorem smooth_spatialJet (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (j : ℕ) :
    ContDiffOn ℝ ∞ (spatialJet j G) U := by
  induction j with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hG).congr
      fun p _ => spatialJet_zero G p
  | succ j ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
    have hc := (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
    refine (e.symm.contDiff.comp_contDiffOn hc).congr ?_
    intro p hp
    have he := (smooth_slice_derivative hU ih hp).fderiv
    change fderiv ℝ (iteratedFDeriv ℝ j fun x => G (p.1, x)) p.2 = _ at he
    rw [fderiv_iteratedFDeriv] at he
    change spatialJet (j + 1) G p = e.symm _
    exact e.eq_symm_apply.mpr he

theorem spatialRegular_of_smooth (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    SpatialRegular ⊤ U G where
  cont := hG.continuousOn
  continuous_jet j _ := (smooth_spatialJet hU hG j).continuousOn
  diff_jet j _ _ hp :=
    (smooth_slice_derivative hU (smooth_spatialJet hU hG j) hp).differentiableAt

theorem Solution.smooth_on_open {I : Set ℝ} {z : ℝ → E} (h : Solution U V I z)
    (hI : IsOpen I) (hV : ContDiffOn ℝ ∞ V U) : ContDiffOn ℝ ∞ z I := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using h.cont
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun t ht => (h.hasDerivWithinAt t ht).differentiableWithinAt, by simp, ?_⟩
    exact ((hV.of_le (m := (n : ℕ∞ω)) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp
      (contDiffOn_id.prodMk ih) (fun t ht => h.graph t ht)).congr fun t ht =>
        ((h.hasDerivWithinAt t ht).hasDerivAt (hI.mem_nhds ht)).deriv

end Curvature.Optical
