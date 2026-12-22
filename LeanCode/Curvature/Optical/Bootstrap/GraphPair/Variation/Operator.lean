import Curvature.Optical.Bootstrap.GraphPair.Variation.Core
import Curvature.Optical.Bootstrap.GraphPair.Variation.Paths

/-!
# The first variation on the common H¹ domain

For step 2 of `st:fd113-1:graph-pair` each term is a continuous
bilinear map on spatial classes. Moving the lapse to the gradient
in the first product proves continuity on varying inputs directly.
The separate norms in the pointwise bound are needed before
integration in time.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.FaceTraces (grad grad_strong)
open Sobolev (L2Class Hs Gradient)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s G : ℝ} (A : SmallFace C p K₀ h η s)
    (N : ∀ t, Massive.Graph.Models block₁ (A.family.slice t) G)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩
local instance : ENNReal.HolderTriple 4 2 (4/3) :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩

namespace Variation

theorem strain_continuous {v : Time s → L2Class 2 (Gradient 2 W₁)} (hv : Continuous v) :
    Continuous (fun t => strainTerm.holder (4/3) (strain A t) (v t)) := by
  obtain ⟨a,ha,ha'⟩ := GraphSource.quartic (mul_nonneg (Low.flat_pos K₀ 2).le A.positive.le)
    (Massive.Commutator.list_smooth A.setting (CutTrace.chi_smooth A.setting)).continuousOn
    A.chi_flat C A.duration
  obtain ⟨w,hw,hw'⟩ := weighted A hv
  let L := strainTerm.holderL (volume : Measure X) 4 2 (4/3)
  refine ((L.continuous.comp ha).clm_apply hw).congr fun t => ?_
  apply Lp.ext
  refine (strainTerm.coeFn_holder (r := 4/3) (a t) (w t)).trans
    (EventuallyEq.trans ?_ (strainTerm.coeFn_holder (strain A t) (v t)).symm)
  filter_upwards [(ha' t).1,hw' t,strain_ae A t] with x hx hw hs
  simp only [hx,hw,hs,strain_eq,map_smul,smul_apply]

theorem torsion_product_continuous {u : Time s → Hs 1 2 W₁} (hu : Continuous u) :
    Continuous (fun t => torsionTerm.holder (4/3) (input (u t)) (torsion A t)) :=
  ((torsionTerm.holderL (volume : Measure X) 4 2 (4/3)).continuous.comp
    (input_continuous.comp hu)).clm_apply (torsion_continuous A)

end Variation

open Variation (strainTerm torsionTerm strain torsion input)

/-- Derivative of the coefficients at a fixed input in the common domain. -/
def variation (t : Time s) (u : Hs 1 2 W₁) : Lp W₁ (4/3) (volume : Measure X) :=
  strainTerm.holder (4/3) (strain A t) (grad (N t) u) +
    torsionTerm.holder (4/3) (input u) (torsion A t)

theorem variation_formula (t : Time s) (u : Hs 1 2 W₁) :
    ⇑(variation A N t u) =ᵐ[volume] fun x =>
      strainTerm (A.setting.list A.setting.K (t,x)) (grad (N t) u x) +
      torsionTerm (Hs.physical zero_le_one u x) (A.setting.list A.setting.torsionQ (t,x)) := by
  refine (Lp.coeFn_add _ _).trans (((strainTerm.coeFn_holder _ _).add
    (torsionTerm.coeFn_holder _ _)).trans ?_)
  filter_upwards [Variation.strain_ae A t,Variation.torsion_ae A t,Variation.input_ae u]
    with x h₁ h₂ h₃
  simp only [Pi.add_apply,h₁,h₂,h₃]

theorem variation_ae {f : X → W₁} {u : Hs 1 2 W₁} (hf : ContDiff ℝ ∞ f)
    (he : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] f) (t : Time s) :
    ⇑(variation A N t u) =ᵐ[volume] fun x => coreVariation A f (t,x) := by
  refine (variation_formula A N t u).trans ?_
  filter_upwards [he,Variation.rows_ae A N hf he t] with x hx hg
  simp only [hx,hg,coreVariation_eq A hf]

theorem variation_sub (t : Time s) (u v : Hs 1 2 W₁) :
    variation A N t (u-v) = variation A N t u - variation A N t v := by
  let L := strainTerm.holderL (volume : Measure X) 4 2 (4/3) (strain A t)
  let R := (torsionTerm.holderL (volume : Measure X) 4 2 (4/3)).flip (torsion A t)
  have he (w) : variation A N t w = L (grad (N t) w) + R (input w) := rfl
  rw [he,he,he,Variation.input_sub,map_sub (grad (N t)),map_sub L,map_sub R,sub_add_sub_comm]

theorem variation_continuous (hG : 1 ≤ G) {u : Time s → Hs 1 2 W₁} (hu : Continuous u) :
    Continuous (fun t => variation A N t (u t)) :=
  (Variation.strain_continuous A ((grad_strong A.family N (zero_le_one.trans hG)).joint.comp
    (continuous_id.prodMk hu))).add (Variation.torsion_product_continuous A hu)

/-- Keep the norm of the undifferentiated input in the second product. -/
theorem variation_le (hG : 1 ≤ G) (t : Time s) (u : Hs 1 2 W₁) :
    ‖variation A N t u‖ ≤
      ‖strainTerm‖ * ‖strain A t‖ * (2*G * ‖u‖) +
      ‖torsionTerm‖ * ‖input u‖ * ‖torsion A t‖ := by
  have hg := (grad_strong A.family N (zero_le_one.trans hG)).bound t u
  exact (norm_add_le _ _).trans (add_le_add
    ((strainTerm.norm_holder_apply_apply_le (r := 4/3) _ _).trans
      (mul_le_mul_of_nonneg_left hg (by positivity)))
    (torsionTerm.norm_holder_apply_apply_le (r := 4/3) _ _))

/-- A qualitative bound suffices for the compact approximation on the fixed face. -/
theorem variation_uniform (hG : 1 ≤ G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t u v, ‖variation A N t u - variation A N t v‖ ≤ R * ‖u-v‖ := by
  obtain ⟨m,hm⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Variation.torsion_continuous A).continuousOn
  have hc := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
  have hk := Variation.strainCost_nonneg K₀
  have hη := A.positive
  refine ⟨‖strainTerm‖ * (Variation.strainCost K₀ * η) * (2*G) +
    ‖torsionTerm‖ * Sharp.PlaneSobolev.C (1/2) * |m|,by positivity,fun t u v => ?_⟩
  rw [← variation_sub]
  refine (variation_le A N hG t (u-v)).trans ?_
  have hQ := (hm t (mem_univ t)).trans (le_abs_self m)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Variation.strain_bound A t) (norm_nonneg strainTerm))
    (show 0 ≤ 2*G * ‖u-v‖ by positivity)
  have h₂ := mul_le_mul
    (mul_le_mul_of_nonneg_left (Variation.input_le (u-v)) (norm_nonneg torsionTerm))
    hQ (norm_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Curvature.Optical.Bootstrap.GraphPair
