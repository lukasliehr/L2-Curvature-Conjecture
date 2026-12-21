import Curvature.Initial.Annulus.InputBounds
import Curvature.Initial.Continuity.Prepared

/-!
# From multi-index sizes to the ordered Cartesian norm

Lemma 45.2 (`st:initial-cont:normalized-preparation`). Group the
ordered derivatives at each point by their multiplicity index.
No input size or positivity assumptions are needed for this step.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Preparation

open Extension.Classical (Word toIndex classicalPartial sum_word_bounds X Matrix3)
open Weighted (JetIndex StringIndex directions unweightedNorm)
open Parabolic.Graph (Field)
open Sobolev (directional)
open Continuity (orderedLength orderedNorm orderedLength_sq)

private def one : Fin 3 ≃ StringIndex 1 :=
  ⟨fun i _ => i,fun v => v 0,fun _ => rfl,fun v => funext fun _ =>
    congrArg v (Subsingleton.elim _ _)⟩

private theorem first (g : Field) (x : X) :
    (∑ v : StringIndex 1, ‖directional (directions v) (fun y => g y - 1) x‖^2) =
      ∑ i, ‖RicciCoordinates.grad g x i‖^2 := by
  rw [← Equiv.sum_comp one]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [directions,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,
    directional,fderiv_sub_const]
  rfl

private theorem second (g : Field) (x : X) :
    (∑ v : StringIndex 2, ‖directional (directions v) (fun y => g y - 1) x‖^2) =
      ∑ i, ∑ j, ‖RicciCoordinates.hess g x i j‖^2 := by
  let e : (Fin 3 × StringIndex 1) ≃ StringIndex 2 := Fin.consEquiv (fun _ => Fin 3)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp one]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [directions,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,
    directional,fderiv_sub_const]
  rfl

theorem pointwise {g : Field} (hg : ContDiff ℝ ∞ g) (x : X) :
    ‖orderedLength g x‖ₑ ^ 2 =
      ∑ v : Word 2, ‖classicalPartial (toIndex v).val (fun y => g y - 1) x‖ₑ ^ 2 := by
  have he (v : Word 2) :
      classicalPartial (toIndex v).val (fun y => g y - 1) x =
      directional (directions v.2) (fun y => g y - 1) x := by
    have hc : ContDiffOn ℝ v.1.val (fun y => g y - 1) univ :=
      (hg.sub contDiff_const).contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
    exact (Sobolev.directional_perm isOpen_univ hc (by simp [directions])
      (Weighted.directions_perm v.2) (mem_univ x)).symm
  simp only [he,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,orderedLength_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),Fintype.sum_sigma]
  conv_rhs => rw [Fin.sum_univ_three]
  change _ = ENNReal.ofReal
    ((∑ v : StringIndex 0, ‖directional (directions v) (fun y => g y - 1) x‖^2) +
      (∑ v : StringIndex 1, ‖directional (directions v) (fun y => g y - 1) x‖^2) +
      ∑ v : StringIndex 2, ‖directional (directions v) (fun y => g y - 1) x‖^2)
  rw [first,second]
  conv_rhs => rw [Fintype.sum_unique]
  simp [directions,directional]

private theorem square (f : X → Matrix3) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) two_ne_zero

theorem ordered_bound {g : Field} (hg : ContDiff ℝ ∞ g) :
    orderedNorm g ≤ ENNReal.ofReal (Real.sqrt 2) *
      unweightedNorm ⊤ 2 (fun x => g x - 1) := by
  let f := fun y => g y - 1
  have hf : ContDiff ℝ ∞ f := hg.sub contDiff_const
  have hh (α : JetIndex 2) : Weighted.derivative ⊤ α.val f =ᵐ[volume] classicalPartial α.val f := by
    have hd := Weighted.derivative_classical (Ω := ⊤) (hf.contDiffOn.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) (Weighted.mem_indices.mp α.property)
    rw [Weighted.vol_top,Mixed.derivs_axis] at hd
    exact hd
  have hm (v : Word 2) : Measurable (fun x => ‖classicalPartial (toIndex v).val f x‖ₑ ^ 2) := by
    have hc : Continuous (classicalPartial (toIndex v).val f) := by
      rw [classicalPartial,← Mixed.derivs_axis]
      exact (contDiffOn_univ.mp (Mixed.smooth_derivs Sobolev.axis hf.contDiffOn
        isOpen_univ _)).continuous
    simp only [← ofReal_norm]
    exact hc.norm.measurable.ennreal_ofReal.pow_const _
  have he : orderedNorm g ^ 2 =
      ∑ v : Word 2, eLpNorm (classicalPartial (toIndex v).val f) 2 volume ^ 2 := by
    have H : orderedNorm g ^ 2 = ∫⁻ x, ‖orderedLength g x‖ₑ ^ 2 := by
      simpa [orderedNorm] using
        eLpNorm_nnreal_pow_eq_lintegral (f := orderedLength g) (μ := volume) (p := 2) two_ne_zero
    rw [H]
    simp_rw [pointwise hg,square]
    exact lintegral_finsetSum _ (fun v _ => hm v)
  apply Weighted.le_of_sq_eNorm
  rw [he,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num),
    Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top]
  have h := (sum_word_bounds (m := 2) (fun α =>
    eLpNorm (classicalPartial α.val f) 2 volume ^ 2)).2
  simp only [show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_ofNat]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun α _ => by rw [eLpNorm_congr_ae (hh α)])

end Curvature.Initial.Annulus.Preparation
