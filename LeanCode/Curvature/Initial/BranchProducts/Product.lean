import Curvature.Initial.BranchProducts.Derivative
import Curvature.Heat.Holder

/-!
# Products in the time derivative of the variable-coefficient source

Apply the planar multiplier only after taking a classical time
derivative. The product containing the coefficient derivative is
both an L² function and a distribution estimated in H^(-1/2).
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.BranchProducts
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open PlanarMultipliers (Field Core Second secondCost)
open Horizontal.FourierDerivative (part derivative)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open PlanarMultipliers (constant constant_one fourth core_rep second four_pos)
open Sharp.PlaneSobolev (C)

variable {m f : Field} {s : ℝ} {u : Horizontal s}

/-- A test in H^(1/2) is in L⁴, so its product with m can be
paired in L² with f. -/
theorem weak_product (hm : MemLp m 4 volume) (hf : MemLp f 2 volume) :
    size (-(1/2)) (m*f) ≤ ENNReal.ofReal (C (1/2) * lpNorm m 4 volume * lpNorm f 2 volume) := by
  letI : ENNReal.HolderTriple 4 2 (4/3) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hp : MemLp (m*f) (4/3) volume := hf.mul hm
  have hn := mul_nonneg (mul_nonneg PlanarMultipliers.four_pos.le
    (show 0 ≤ lpNorm m 4 volume from lpNorm_nonneg))
    (show 0 ≤ lpNorm f 2 volume from lpNorm_nonneg)
  refine (ForcedStrip.Measurable.sublevel (hp.locallyIntegrable (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num)) hn _).mpr ?_
  intro φ
  have hφ := fourth le_rfl (core_rep (1/2) φ)
  have he : MemLp (⇑φ * m) 2 volume := hm.mul hφ.1
  obtain ⟨hi,hb⟩ := Heat.holder ENNReal.inv_two_add_inv_two he hf
  refine (norm_integral_le_of_norm_le hi ?_).trans (hb.trans ?_)
  · filter_upwards with y
    simp only [Pi.mul_apply,norm_mul,mul_assoc,le_refl]
  refine (mul_le_mul_of_nonneg_right ((PlanarMultipliers.product_lp hφ.1 hm).trans
    (mul_le_mul_of_nonneg_right hφ.2 lpNorm_nonneg)) lpNorm_nonneg).trans_eq ?_
  rw [neg_neg]
  ring

theorem derivative_mem (i : Fin 2) {F : Horizontal 3} (hf : Represents f F)
    (sf : ContDiff ℝ ∞ f) :
    MemLp (part i f) 2 volume ∧ MemLp (part i f) 4 volume := by
  have hh := derivative_rep i hf sf
  exact ⟨(Lp.memLp _).ae_eq (PlanarMultipliers.physical (by norm_num) hh),
    (fourth (by norm_num) hh).1⟩

theorem derivative_norm (i : Fin 2) {F : Horizontal 3} (hf : Represents f F)
    (sf : ContDiff ℝ ∞ f) :
    lpNorm (part i f) 2 volume ≤ ‖Hs.lower (by norm_num : (1:ℝ) ≤ 3) F‖ := by
  obtain ⟨v,hv,he⟩ := derivative_at i hf sf (by norm_num : (1:ℝ) ≤ 3)
    (by norm_num : (1:ℝ)-1 = 0)
  have hn := Hs.physical_norm_le le_rfl v
  rw [Lp.norm_def,eLpNorm_congr_ae (PlanarMultipliers.physical le_rfl hv),
    toReal_eLpNorm (derivative_mem i hf sf).1.1] at hn
  exact hn.trans he

variable {σ : ℝ}

/-- The L² realization induces the very same negative-order class. -/
theorem rate_term (i : Fin 2) {F : Horizontal 3} (hf : Represents f F)
    (sf : ContDiff ℝ ∞ f) (hm : MemLp m 4 volume) (hk : lpNorm m 4 volume ≤ σ) :
    MemLp (m * part i f) 2 volume ∧ ∃ v : Horizontal (-3/2),
      Represents (m * part i f) v ∧
        ‖v‖ ≤ C (1/2) * σ * ‖Hs.lower (by norm_num : (1:ℝ) ≤ 3) F‖ := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨hg,hg'⟩ := derivative_mem i hf sf
  have hl : MemLp (m * part i f) 2 volume := hg'.mul hm
  have he := (ForcedStrip.Norms.represents_L2 hl).lower (by norm_num : (-3/2:ℝ) ≤ 0)
  refine ⟨hl,_,he,?_⟩
  have ht := (ForcedStrip.Norms.lower_le (by norm_num : (-3/2:ℝ) ≤ -(1/2))
    (m * part i f)).trans (weak_product hm hg)
  rw [he.size_eq,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg PlanarMultipliers.four_pos.le lpNorm_nonneg) lpNorm_nonneg)] at ht
  exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hk PlanarMultipliers.four_pos.le) (derivative_norm i hf sf)
    lpNorm_nonneg (mul_nonneg PlanarMultipliers.four_pos.le (lpNorm_nonneg.trans hk)))

theorem coefficient_term (i : Fin 2) {F : Horizontal 3} (hf : Represents f F)
    (sf : ContDiff ℝ ∞ f) (hm : Second m) (hk : secondCost m ≤ 3 * σ)
    {t b : ℝ} (ht : t ≤ 3) (he : t-1 = b) (hb : |b| ≤ 3/2) :
    ∃ v : Horizontal b, Represents (m * part i f) v ∧
      ‖v‖ ≤ constant * (3 * σ) * ‖Hs.lower ht F‖ := by
  obtain ⟨A⟩ := second hm hb
  obtain ⟨z,hz,hz'⟩ := derivative_at i hf sf ht he
  have hK := zero_le_one.trans constant_one
  refine ⟨_,A.l2 (derivative_mem i hf sf).1 hz,(A.estimate z).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hk hK) hz' (norm_nonneg _)
    (mul_nonneg hK ((PlanarMultipliers.secondCost_nonneg m).trans hk))

end Curvature.Initial.BranchProducts
