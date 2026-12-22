import Curvature.Optical.Massive.Slice.Morrey.Bound
import Curvature.Optical.Massive.Slice.Morrey.Coordinate

/-!
# Norms of the three coordinate terms

For `st:a16-massive:slice`, the inverse frame is uniformly bounded.
A preliminary estimate on a compact support uses only continuity
of the connection form. After Morrey supplies boundedness, the
quantitative version uses the global L⁴ bound of the form.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive.Slice.Morrey

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient)
open Sharp.PlaneSobolev (C C_pos half_range)
open Graph.Perturbation (entry_le)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W]
    {C₀ h η L : ℝ} {P : Small C₀ h η}

theorem rotation_bound (P : Small C₀ h η) :
    MemLp P.Γ 4 volume ∧ lpNorm P.Γ 4 volume ≤ C₀ * η := by
  have hc : ContDiff ℝ ∞ P.Γ := (contDiff_piLp 2).mpr P.gamma_regular
  refine ⟨⟨hc.continuous.aestronglyMeasurable,P.rotation_L4.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [← toReal_eLpNorm hc.continuous.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg P.positive.le P.bounds.size.1) P.rotation_L4

theorem norm_le_add (g : Gradient 2 W) : ‖g‖ ≤ ‖g 0‖ + ‖g 1‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  nlinarith only [mul_nonneg (norm_nonneg (g 0)) (norm_nonneg (g 1))]

theorem frame_bound [NormedSpace ℝ W] (P : Small C₀ h η) (x : X) (i : Fin 2)
    (v : Gradient 2 W) : ‖∑ a, P.inverseFrame x a i • v a‖ ≤ 4 * ‖v‖ := by
  have he (a : Fin 2) : ‖P.inverseFrame x a i • v a‖ ≤ 2 * ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((entry_le _ _ _).trans (P.inverseFrame_norm x))
      (PiLp.norm_apply_le v a) (norm_nonneg _) (by norm_num)
  rw [Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (he 0) (he 1)).trans_eq (by ring))

variable [InnerProductSpace ℂ W] [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    {D : Block W} {F u : Hs 1 2 W} {G g : L2Class 2 (Gradient 2 W)} {θ : X → ℝ}
    {v : Hs (1/2) 2 (Gradient 2 W)}

abbrev one (u : Hs 1 2 W) := value zero_le_one u

abbrev half (v : Hs (1/2) 2 (Gradient 2 W)) := value half_range.1.le v

theorem estimate_point (H : GradientEq D P.toPlane F G) (hθ : ContDiff ℝ ∞ θ)
    (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L)
    (hu : ⇑(one u) =ᵐ[volume] fun x => θ x • one F x)
    (hv : ⇑(half v) =ᵐ[volume] fun x => θ x • G x)
    (hg : HasWeakGradient ⊤ (one u) g) :
    ∀ᵐ x ∂volume, ‖g x‖ ≤ (2*L)*‖one F x‖ + 8*‖half v x‖ +
      (2*‖D.S‖)*‖P.Γ x‖*‖one u x‖ := by
  filter_upwards [H.coordinate hθ hu hv hg] with x hx
  have he (i : Fin 2) : ‖g x i‖ ≤ L*‖one F x‖ + 4*‖half v x‖ +
      ‖P.Γ x‖*(‖D.S‖*‖one u x‖) := by
    rw [hx]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ (frame_bound P x i (half v x)))) ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        (((fderiv ℝ θ x).le_opNorm _).trans (by rw [Sobolev.norm_axis,mul_one]; exact hL x))
        (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le (P.Γ x) i) (D.S.le_opNorm _)
        (norm_nonneg _) (norm_nonneg _)
  exact (norm_le_add _).trans ((add_le_add (he 0) (he 1)).trans_eq (by ring))

omit [IsScalarTower ℝ ℂ W] in
theorem cutoff_four (hb : ∀ x, |θ x| ≤ 1) (hu : ⇑(one u) =ᵐ[volume] fun x => θ x • one F x) :
    MemLp (one u) 4 volume ∧ lpNorm (one u) 4 volume ≤ C (1/2) * ‖F‖ := by
  obtain ⟨hf,hf'⟩ := quartic (by norm_num : (1:ℝ)/2 ≤ 1) F
  have he : ∀ᵐ x ∂volume, ‖one u x‖ ≤ 1 * ‖one F x‖ := hu.mono fun x hx => by
    rw [hx,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hh := bounded_lp (Lp.aestronglyMeasurable (one u)) hf zero_le_one he
  rw [one_mul] at hh
  exact ⟨hh.1,hh.2.trans hf'⟩

theorem preliminary (H : GradientEq D P.toPlane F G) (hθ : ContDiff ℝ ∞ θ)
    (hk : HasCompactSupport θ) (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L)
    (hu : ⇑(one u) =ᵐ[volume] fun x => θ x • one F x)
    (hv : ⇑(half v) =ᵐ[volume] fun x => θ x • G x)
    (hg : HasWeakGradient ⊤ (one u) g) : MemLp g 4 volume := by
  have hc : ContDiff ℝ ∞ P.Γ := (contDiff_piLp 2).mpr P.gamma_regular
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport θ) from hk).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  have hl := (norm_nonneg _).trans (hL 0)
  have hz : 0 ≤ max 0 B := le_max_left _ _
  refine (three (Lp.aestronglyMeasurable g)
    (quartic (by norm_num : (1:ℝ)/2 ≤ 1) F).1 (quartic le_rfl v).1
    (quartic (by norm_num : (1:ℝ)/2 ≤ 1) u).1 (by positivity : 0 ≤ 2*L)
    (by norm_num : (0:ℝ) ≤ 8) (by positivity : 0 ≤ 2*‖D.S‖*max 0 B) ?_).1
  filter_upwards [estimate_point H hθ hL hu hv hg,hu] with x hx he
  apply hx.trans
  refine add_le_add le_rfl ?_
  by_cases hm : x ∈ tsupport θ
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hB x hm).trans
      (le_max_right _ _)) (by positivity)) (norm_nonneg _)
  · change _ * ‖one u x‖ ≤ _ * ‖one u x‖
    rw [he,image_eq_zero_of_notMem_tsupport hm,zero_smul,norm_zero,mul_zero,mul_zero]

theorem quantitative (H : GradientEq D P.toPlane F G) (hθ : ContDiff ℝ ∞ θ)
    (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L)
    (hu : ⇑(one u) =ᵐ[volume] fun x => θ x • one F x)
    (hv : ⇑(half v) =ᵐ[volume] fun x => θ x • G x)
    (hg : HasWeakGradient ⊤ (one u) g) (ht : MemLp (one u) ⊤ volume) :
    MemLp g 4 volume ∧ lpNorm g 4 volume ≤ (2*L)*(C (1/2)*‖F‖) + 8*(C (1/2)*‖v‖) +
      (2*‖D.S‖*lpNorm (one u) ⊤ volume)*(C₀*η) := by
  have hl := (norm_nonneg _).trans (hL 0)
  have hsup : ∀ᵐ x ∂volume, ‖one u x‖ ≤ lpNorm (one u) ⊤ volume := by
    rw [← toReal_eLpNorm ht.1]
    filter_upwards [enorm_ae_le_eLpNormEssSup (one u) volume] with x hx
    exact (toReal_enorm (one u x)).symm.trans_le (ENNReal.toReal_mono ht.2.ne hx)
  obtain ⟨hf,hf'⟩ := quartic (by norm_num : (1:ℝ)/2 ≤ 1) F
  obtain ⟨hw,hw'⟩ := quartic le_rfl v
  obtain ⟨hr,hr'⟩ := rotation_bound P
  have hn : 0 ≤ 2*‖D.S‖*lpNorm (one u) ⊤ volume :=
    mul_nonneg (by positivity) lpNorm_nonneg
  have he : ∀ᵐ x ∂volume, ‖g x‖ ≤ 2*L*‖one F x‖ + 8*‖half v x‖ +
      2*‖D.S‖*lpNorm (one u) ⊤ volume*‖P.Γ x‖ := by
    filter_upwards [estimate_point H hθ hL hu hv hg,hsup] with x hx ht'
    exact hx.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*‖D.S‖*‖P.Γ x‖)).trans_eq
        (mul_right_comm _ _ _)))
  obtain ⟨hm,hb⟩ := three (Lp.aestronglyMeasurable g) hf hw hr (by positivity : 0 ≤ 2*L)
    (by norm_num : (0:ℝ) ≤ 8) hn he
  exact ⟨hm,hb.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf' (by positivity))
    (mul_le_mul_of_nonneg_left hw' (by norm_num))) (mul_le_mul_of_nonneg_left hr' hn))⟩

end Curvature.Optical.Massive.Slice.Morrey
