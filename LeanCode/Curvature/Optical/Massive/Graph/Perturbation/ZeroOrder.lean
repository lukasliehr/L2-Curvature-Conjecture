import Curvature.Optical.Massive.Graph.Inputs
import Curvature.Sharp.Sobolev.FirstOrder

/-!
# An L⁴ coefficient times the undifferentiated input

Both input orders dominate one half. Hence the zeroth order term
always lies in L², which embeds contractively into both output
spaces. The linear map below retains the original chart distribution.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Perturbation

open Sharp (X)
open Sharp.PlaneSobolev (C C_pos half_range four_exponent embedding)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {a b M : ℝ} {m : X → ℝ}

theorem four (hb : 1/2 ≤ b) (u : Hs b 2 W) :
    eLpNorm (Hs.physical (half_range.1.le.trans hb) u) 4 volume ≤
      ENNReal.ofReal (C (1/2)) * ‖u‖ₑ := by
  have he : Hs.physical half_range.1.le (Hs.lower hb u) =
      Hs.physical (half_range.1.le.trans hb) u := by
    unfold Hs.physical
    simp only [ContinuousLinearMap.comp_apply, Hs.lower_trans]
  have hh := embedding half_range (Hs.lower hb u)
  rw [he, four_exponent, show ENNReal.ofReal 4 = 4 by norm_num] at hh
  exact hh.trans (mul_le_mul_right (by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hs.norm_lower_le hb u)) _)

theorem product (hb : 1/2 ≤ b) (hm : Continuous m) (hM : 0 ≤ M)
    (h4 : eLpNorm m 4 volume ≤ ENNReal.ofReal M) (S : W →L[ℂ] W) (u : Hs b 2 W) :
    ∃ v : L2Class 2 W,
      ⇑v =ᵐ[volume] (fun x => m x • S (Hs.physical (half_range.1.le.trans hb) u x)) ∧
        ‖v‖ ≤ M * (‖S‖ * C (1/2)) * ‖u‖ := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  let f := Hs.physical (half_range.1.le.trans hb) u
  have hs := S.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  have he : eLpNorm (S ∘ ⇑f) 4 volume ≤
      ENNReal.ofReal ‖S‖ * (ENNReal.ofReal (C (1/2)) * ‖u‖ₑ) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => S.le_opNorm (f x)) 4).trans
      (mul_le_mul_right (four hb u) _)
  have hc := C_pos half_range
  have h : eLpNorm (fun x => m x • S (f x)) 2 volume ≤
      ENNReal.ofReal (M * (‖S‖ * C (1/2)) * ‖u‖) := by
    rw [mul_assoc, mul_assoc, ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (norm_nonneg S),
      ENNReal.ofReal_mul hc.le, ofReal_norm u]
    exact (eLpNorm_smul_le_mul_eLpNorm hs hm.aestronglyMeasurable).trans (mul_le_mul' h4 he)
  have hf : MemLp (fun x => m x • S (f x)) 2 :=
    ⟨hm.aestronglyMeasurable.smul hs,h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf.toLp _, hf.coeFn_toLp, ?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae hf.coeFn_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

theorem product_map (hb : 1/2 ≤ b) (hm : Continuous m) (hM : 0 ≤ M)
    (h4 : eLpNorm m 4 volume ≤ ENNReal.ofReal M) (S : W →L[ℂ] W) :
    ∃ T : Hs b 2 W →L[ℂ] L2Class 2 W,
      ∀ u, ⇑(T u) =ᵐ[volume] (fun x => m x • S (Hs.physical (half_range.1.le.trans hb) u x)) ∧
        ‖T u‖ ≤ M * (‖S‖ * C (1/2)) * ‖u‖ := by
  choose v hv hn using product hb hm hM h4 S
  let P := Hs.physical (d := 2) (E := W) (half_range.1.le.trans hb)
  let T : Hs b 2 W →ₗ[ℂ] L2Class 2 W := {
    toFun := v
    map_add' u w := by
      apply Lp.ext
      refine (hv _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      rw [map_add]
      filter_upwards [hv u, hv w, Lp.coeFn_add (P u) (P w)] with x hu hw hx
      simp only [P] at hx
      simp only [Pi.add_apply, hu, hw, hx, map_add, smul_add]
    map_smul' c u := by
      apply Lp.ext
      refine (hv _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
      rw [map_smul]
      filter_upwards [hv u, Lp.coeFn_smul c (P u)] with x hu hx
      simp only [P] at hx
      simp only [Pi.smul_apply, hu, hx, map_smul]
      exact smul_comm _ _ _ }
  exact ⟨T.mkContinuous _ hn, fun u => ⟨hv u, hn u⟩⟩

theorem zeroOrder (ha : a = 0 ∨ a = -(1/2)) (hm : Continuous m) (hM : 0 ≤ M)
    (h4 : eLpNorm m 4 volume ≤ ENNReal.ofReal M) (S : W →L[ℂ] W) :
    ∃ T : Hs (a+1) 2 W →L[ℂ] Hs a 2 W, ‖T‖ ≤ M * (‖S‖ * C (1/2)) ∧
      ∀ u, complexInjection a (T u) =
        L1Loc.injection (multiply hm S (physical (order_nonneg ha) u)) := by
  have h₀ : a ≤ 0 := by rcases ha with rfl | rfl <;> norm_num
  have h₁ : 1/2 ≤ a+1 := by rcases ha with rfl | rfl <;> norm_num
  obtain ⟨T,hT⟩ := product_map h₁ hm hM h4 S
  let U := (Hs.zeroEquiv 2 W).symm
  refine ⟨Hs.lower h₀ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T, ?_, fun u => ?_⟩
  · have hc := C_pos half_range
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => ?_)
    change ‖Hs.lower h₀ (U (T u))‖ ≤ _
    exact (Hs.norm_lower_le h₀ _).trans ((U.norm_map _).trans_le (hT u).2)
  have he : multiply hm S (physical (order_nonneg ha) u) = physical le_rfl (U (T u)) := by
    apply L1Loc.ext
    refine (multiply_ae _ _ _).trans (EventuallyEq.trans ?_ (physical_ae _ _).symm)
    rw [Hs.physical_zero, show Hs.zeroEquiv 2 W (U (T u)) = T u from U.symm_apply_apply _]
    filter_upwards [(hT u).1, physical_ae (order_nonneg ha) u] with x hx hp
    rw [hp,hx]
  rw [he, physical_injection]
  refine Subtype.ext (funext fun φ => ?_)
  rw [complexInjection_apply, complexInjection_apply, ContinuousLinearMap.comp_apply,
    Hs.action_lower]
  rfl

end Curvature.Optical.Massive.Graph.Perturbation
