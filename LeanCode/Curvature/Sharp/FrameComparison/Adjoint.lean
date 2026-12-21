import Curvature.Sharp.Frame.Pivot
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoint of the two order-zero frame maps

The calculation only uses the two pointwise area bounds.
Both multiplication maps act on Lebesgue classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Frame

open Sobolev (L2Class axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : X → ℝ}

def multiply (hm : MemLp m ⊤ volume) : L2Class 2 E →L[ℝ] L2Class 2 E :=
  (ContinuousLinearMap.lsmul ℝ (E := E) ℝ).holderL volume ⊤ 2 2 (hm.toLp _)

theorem multiply_ae (hm : MemLp m ⊤ volume) (v : L2Class 2 E) :
    ⇑(multiply hm v) =ᵐ[volume] fun x => m x • v x := by
  let L := ContinuousLinearMap.lsmul ℝ (E := E) ℝ
  filter_upwards [L.coeFn_holder (r := 2) (hm.toLp _) v,hm.coeFn_toLp] with x hx he
  exact hx.trans (congrArg (· • v x) he)

namespace Leaf

variable {K : ℝ} (L : Leaf K)

theorem inv_density_le (x : X) : (L.P.ρ x)⁻¹ ≤ K := by
  exact (inv_le_comm₀ (L.P.density_pos x) L.P.pos).mpr (L.P.density x).1

theorem density_mem : MemLp L.P.ρ ⊤ volume :=
  ⟨L.P.density_smooth.continuous.aestronglyMeasurable,
    (eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
      (Real.norm_of_nonneg (L.P.density_pos x).le).trans_le (L.P.density x).2)).trans_lt
      ENNReal.ofReal_lt_top⟩

theorem inv_density_mem : MemLp (fun x => (L.P.ρ x)⁻¹) ⊤ volume :=
  ⟨(L.P.density_smooth.continuous.inv₀ (fun x => (L.P.density_pos x).ne')).aestronglyMeasurable,
    (eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
      (Real.norm_of_nonneg (inv_nonneg.mpr (L.P.density_pos x).le)).trans_le
        (L.inv_density_le x))).trans_lt ENNReal.ofReal_lt_top⟩

theorem weighted_integral (g : X → ℝ) :
    (∫ x, g x ∂L.P.μ) = ∫ x, L.P.ρ x * g x := by
  rw [Heat.Plane.Comparable.μ,integral_withDensity_eq_integral_toReal_smul
    L.P.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (L.P.density_pos x).le,smul_eq_mul]

variable (r : ℕ)

theorem read_adjoint : ContinuousLinearMap.adjoint (L.read r).toContinuousLinearMap =
    (L.read r).symm.toContinuousLinearMap ∘L multiply L.inv_density_mem := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  rw [L2.inner_def,L2.inner_def,weighted_integral]
  apply integral_congr_ae
  filter_upwards [L.P.ae_iff.mp (L.unread_ae r (multiply L.inv_density_mem v)),
    multiply_ae L.inv_density_mem v,L.read_ae r u] with x hx ht hu
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe,hx,ht,hu,real_inner_smul_left,
    mul_inv_cancel_left₀ (L.P.density_pos x).ne']

theorem unread_adjoint : ContinuousLinearMap.adjoint (L.read r).symm.toContinuousLinearMap =
    multiply L.density_mem ∘L (L.read r).toContinuousLinearMap := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [L2.inner_def,L2.inner_def,weighted_integral]
  apply integral_congr_ae
  filter_upwards [L.P.ae_iff.mp (L.unread_ae r v),
    multiply_ae L.density_mem (L.read r u),L.read_ae r u] with x hx ht hu
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe,hx,ht,hu,real_inner_smul_left]

end Leaf
end Curvature.Sharp.Frame
