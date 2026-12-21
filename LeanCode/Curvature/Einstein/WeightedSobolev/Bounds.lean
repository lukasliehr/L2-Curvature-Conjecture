import Curvature.Einstein.Weights
import Curvature.Einstein.WeightLimit
import Curvature.Sobolev.Homogeneous

/-!
# Weighted sixth-power estimates

The norm of the extra term in the weak gradient is exactly the product
of the scalar differential norm and the fibre norm. Thus the bound in
`st:einstein-b:weighted-sobolev` keeps the constant 4/√3 in every rank.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein
open Sobolev (Domain Gradient HasWeakGradient S₃ axis)
open Weighted (weight weight_smooth)
open Weights

namespace Weights

theorem differential_norm (L : Domain 3 →L[ℝ] ℝ) :
    ‖(WithLp.toLp 2 (fun j => L (axis j)) : Domain 3)‖ = ‖L‖ := by
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ (Domain 3)).surjective L
  rw [LinearIsometryEquiv.norm_map]
  apply congrArg norm
  ext j
  change ⟪v,axis j⟫ = v j
  simp [axis,EuclideanSpace.inner_single_right]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Domain 3 → E} {η : Domain 3 → ℝ} {R : ℝ}

def productTerm (η : Domain 3 → ℝ) (u : Domain 3 → E) (x : Domain 3) : Gradient 3 E :=
  WithLp.toLp 2 fun j => fderiv ℝ η x (axis j) • u x

theorem productTerm_norm (η : Domain 3 → ℝ) (u : Domain 3 → E) (x : Domain 3) :
    ‖productTerm η u x‖ = ‖fderiv ℝ η x‖ * ‖u x‖ := by
  rw [← differential_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Sobolev.gradient_norm_sq,mul_pow,PiLp.norm_sq_eq_of_L2 _ _,Finset.sum_mul]
  simp only [productTerm,PiLp.toLp_apply,norm_smul,mul_pow]

theorem productTerm_mem (hu : MemLp u 2) (hη : ContDiff ℝ ∞ η)
    (hd : ∀ x, ‖fderiv ℝ η x‖ ≤ 1) :
    MemLp (productTerm η u) 2 ∧ eLpNorm (productTerm η u) 2 volume ≤ eLpNorm u 2 volume := by
  have hc : Continuous (fun z : Domain 3 × E =>
      (WithLp.toLp 2 fun i => fderiv ℝ η z.1 (axis i) • z.2 : Gradient 3 E)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => E)).comp (continuous_pi fun i =>
      (((hη.continuous_fderiv (by simp)).comp
        continuous_fst).clm_apply continuous_const).smul continuous_snd)
  have he (x) : ‖productTerm η u x‖ ≤ ‖u x‖ := by
    rw [productTerm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd x)
  exact ⟨hu.mono (hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hu.1))
    (Eventually.of_forall he),eLpNorm_mono he⟩

theorem truncated_mem (hR : 1 ≤ R) (hu : MemLp u 2) : MemLp (truncated R • u) 2 := by
  apply hu.of_le_mul (c := R) ((truncated_smooth R).continuous.aestronglyMeasurable.smul hu.1)
  apply Eventually.of_forall
  intro x
  rw [Pi.smul_apply',norm_smul,Real.norm_of_nonneg (truncated_pos R x).le]
  exact mul_le_mul_of_nonneg_right ((truncated_bounds hR x).2.trans (min_le_right _ _))
    (norm_nonneg _)

end Weights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Domain 3 → E} {G : Domain 3 → Gradient 3 E} {R : ℝ}

theorem truncated_sobolev (hR : 1 ≤ R) (hu : MemLp u 2) (hw : HasWeakGradient ⊤ u G)
    (hG : MemLp G 2) :
    MemLp (truncated R • u) 6 ∧
      eLpNorm (truncated R • u) 6 volume ≤ ENNReal.ofReal S₃ *
        (eLpNorm (truncated R • G) 2 volume + eLpNorm u 2 volume) := by
  have hx := truncated_mem hR hG
  obtain ⟨hm,hb⟩ := productTerm_mem hu (truncated_smooth R) (truncated_deriv hR)
  let Y := truncated R • G + productTerm (truncated R) u
  have hd : HasWeakGradient ⊤ (truncated R • u) Y :=
    hw.mul_cutoff (truncated_smooth R).contDiffOn
  have hY : MemLp Y 2 := hx.add hm
  obtain ⟨h₆,h₃,_⟩ := Sobolev.Homogeneous.h1_l6 ℝ (G := Y) (truncated_mem hR hu) hd.2
    (fun j => hY.eval_piLp j)
  exact ⟨h₆,h₃.trans (mul_le_mul_right ((eLpNorm_add_le hx.1 hm.1
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add_right hb _)) _)⟩

theorem weighted_sobolev (hu : MemLp u 2) (hw : HasWeakGradient ⊤ u G)
    (hG : MemLp G 2) (hW : MemLp (weight • G) 2) :
    MemLp (weight • u) 6 ∧
      eLpNorm (weight • u) 6 volume ≤ ENNReal.ofReal S₃ *
        (eLpNorm (weight • G) 2 volume + eLpNorm u 2 volume) := by
  let R := fun n : ℕ => (n:ℝ)+1
  have hr (n) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine weight_limit_enorm (m := fun n => truncated (R n))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hW.2,hu.2⟩))
    (fun x => (truncated_tendsto x).comp ht)
    (fun n => (truncated_sobolev (hr n) hu hw hG).1) (fun n => ?_)
  refine (truncated_sobolev (hr n) hu hw hG).2.trans
    (mul_le_mul_right (add_le_add_left (eLpNorm_mono fun x => ?_) _) _)
  rw [Pi.smul_apply',Pi.smul_apply',norm_smul,norm_smul,
    Real.norm_of_nonneg (truncated_pos _ _).le,Real.norm_of_nonneg (Weighted.weight_pos _).le]
  exact mul_le_mul_of_nonneg_right ((truncated_bounds (hr n) x).2.trans (min_le_left _ _))
    (norm_nonneg _)

end Curvature.Einstein
