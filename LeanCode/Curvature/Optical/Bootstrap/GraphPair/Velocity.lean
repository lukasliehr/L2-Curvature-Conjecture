import Curvature.Optical.Bootstrap.GraphPair.Inverse
import Curvature.Sharp.Sobolev.Negative

/-!
# Velocity in the first massive block

Step 3 of `st:fd113-1:graph-pair`. Keep the curvature datum in L²
and apply the inverse of the shifted operator at order −1/2 only to
the correction. The two inclusions into that order preserve the
distributional action. The correction below is added to the datum
in the velocity, so the scalar error uses its negative.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models lower_distribution)
open Massive.Slice (half list list_ae)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "Y" => Lp W₁ (4/3) (volume : Measure X)
local notation "N" => Hs (-(1/2)) 2 W₁
local notation "H" => Hs (1/2) 2 W₁
local notation "lo" => (show (-(1/2):ℝ) ≤ 0 by norm_num)

local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def datumL2 (t : Time s) : X₂ := Fourier.ProductL2.slice volume (GraphSource.datum A) t

theorem datumL2_ae (t : Time s) :
    ⇑(datumL2 A t) =ᵐ[volume] fun y => GraphSource.datum A (t,y) :=
  path_ae (GraphSource.datum_path A) t

theorem datumL2_continuous : Continuous (datumL2 A) :=
  path_continuous (GraphSource.datum_path A)

theorem datumL2_bulk :
    eLpNorm (datumL2 A) 2 (intervalMeasure s) ≤ ENNReal.ofReal (bulkCost K₀ * η) :=
  (path_bulk (GraphSource.datum_path A) (GraphSource.datum_smooth A)).trans_le
    (GraphSource.datum_bulk A)

def dualList : Y →ₗ[ℂ] L1Loc 2 ℂ W₁ where
  toFun g := ⟨g.val,(Lp.memLp g).locallyIntegrable Fact.out⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualList_ae (g : Y) : (dualList g).repr =ᵐ[volume] g := EventuallyEq.rfl

private theorem dual_exponent : (4/3:ℝ≥0∞) = ENNReal.ofReal (Sharp.PlaneSobolev.q (1/2)) := by
  rw [Sharp.PlaneSobolev.dual_four_exponent,ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private theorem dual_embedding {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r = ENNReal.ofReal (Sharp.PlaneSobolev.q (1/2))) :
    ∃ T : Lp W₁ r (volume : Measure X) →L[ℂ] N, ‖T‖ ≤ Sharp.PlaneSobolev.C (1/2) ∧
      ∀ g (φ : Test 2 ℂ), (complexInjection (-(1/2)) (T g)).val φ = ∫ x, φ x • g x := by
  subst r
  refine ⟨Sharp.PlaneSobolev.inclusion half,Sharp.PlaneSobolev.inclusion_bound half,fun g φ => ?_⟩
  rw [complexInjection_apply,Sharp.PlaneSobolev.inclusion_action]
  rfl

def dualEmbedding : Y →L[ℂ] N := (dual_embedding dual_exponent).choose

theorem dualEmbedding_bound (g : Y) : ‖dualEmbedding g‖ ≤ Sharp.PlaneSobolev.C (1/2) * ‖g‖ :=
  dualEmbedding.le_of_opNorm_le (dual_embedding dual_exponent).choose_spec.1 g

theorem dualEmbedding_weak (g : Y) :
    complexInjection (-(1/2)) (dualEmbedding g) = L1Loc.injection (dualList g) :=
  Subtype.ext (funext fun φ => (dual_embedding dual_exponent).choose_spec.2 g φ)

def velocityInput (t : Time s) (g : Y) : N :=
  dualEmbedding g - Complex.I • Hs.lower lo ((Hs.zeroEquiv 2 W₁).symm (datumL2 A t))

def velocityCorrection (t : Time s) (g : Y) : H :=
  (halfShift A M t).symm (velocityInput A t g)

def velocity (t : Time s) (g : Y) : X₂ :=
  datumL2 A t + Hs.physical half.1.le (velocityCorrection A M t g)

theorem velocityCorrection_continuous {g : Time s → Y} (hg : Continuous g) :
    Continuous (fun t => velocityCorrection A M t (g t)) := by
  have hc := (halfInverse_strong A M).joint.comp (continuous_id.prodMk
    ((dualEmbedding.continuous.comp hg).sub
      (((Hs.lower lo).continuous.comp
        ((Hs.zeroEquiv 2 W₁).symm.continuous.comp (datumL2_continuous A))).const_smul Complex.I)))
  unfold velocityCorrection velocityInput
  simpa only [Function.comp_def,id_eq,Pi.sub_apply,Pi.smul_apply,ContinuousLinearEquiv.coe_coe]
    using hc

theorem velocity_continuous {g : Time s → Y} (hg : Continuous g) :
    Continuous (fun t => velocity A M t (g t)) :=
  (datumL2_continuous A).add
    ((Hs.physical half.1.le).continuous.comp (velocityCorrection_continuous A M hg))

theorem velocity_bound (t : Time s) (g k : Y) :
    ‖velocity A M t g - velocity A M t k‖ ≤ 2 * Sharp.PlaneSobolev.C (1/2) * ‖g-k‖ := by
  rw [velocity,velocity,add_sub_add_left_eq_sub,← map_sub,velocityCorrection,velocityCorrection,
    ← map_sub,velocityInput,velocityInput,sub_sub_sub_cancel_right,← map_sub,mul_assoc]
  exact (Hs.physical_norm_le _ _).trans (((halfInverse_strong A M).bound t _).trans
    (mul_le_mul_of_nonneg_left (dualEmbedding_bound _) (by norm_num)))

private theorem list_add (u v : X₂) : list (u+v) = list u + list v := by
  apply L1Loc.ext
  exact (list_ae _).trans ((Lp.coeFn_add u v).trans
    (((list_ae u).add (list_ae v)).symm.trans (L1Loc.repr_add _ _).symm))

theorem velocity_weak (t : Time s) (g : Y) :
    block₁.weakExpr (A.family.slice t).toPlane (list (velocity A M t g)) +
      Complex.I • L1Loc.injection (list (velocity A M t g)) =
    block₁.weakExpr (A.family.slice t).toPlane (list (datumL2 A t)) +
      L1Loc.injection (dualList g) := by
  rw [velocity,list_add,map_add,map_add,smul_add,add_add_add_comm,
    velocityCorrection,halfInverse_weak A M t,velocityInput,map_sub,map_smul,
    lower_distribution,list_zero,dualEmbedding_weak]
  abel

def velocityCost (K₀ B : ℝ) := 2 * (Sharp.PlaneSobolev.C (1/2) * |B| + bulkCost K₀)

theorem velocityCost_nonneg (hK : 1 ≤ K₀) (B : ℝ) : 0 ≤ velocityCost K₀ B := by
  have hc := Sharp.PlaneSobolev.C_pos half
  unfold velocityCost bulkCost GraphSource.fluxCost
  positivity

theorem velocityCorrection_bulk {g : Time s → Y} {B : ℝ} (hg : Continuous g)
    (hb : eLpNorm g 2 (intervalMeasure s) ≤ ENNReal.ofReal (B*η^2)) :
    eLpNorm (fun t => velocityCorrection A M t (g t)) 2 (intervalMeasure s) ≤
      ENNReal.ofReal (velocityCost K₀ B * η) := by
  have hη := A.positive
  have hk := zero_lt_one.trans_le A.input.one
  have hc := Sharp.PlaneSobolev.C_pos half
  have h₀ : 0 ≤ bulkCost K₀ := by unfold bulkCost GraphSource.fluxCost; positivity
  let w := fun t => Complex.I • Hs.lower lo ((Hs.zeroEquiv 2 W₁).symm (datumL2 A t))
  have hw : Continuous w :=
    ((Hs.lower lo).continuous.comp
      ((Hs.zeroEquiv 2 W₁).symm.continuous.comp (datumL2_continuous A))).const_smul Complex.I
  have hw' : eLpNorm w 2 (intervalMeasure s) ≤ ENNReal.ofReal (bulkCost K₀ * η) := by
    refine (eLpNorm_mono ?_).trans (datumL2_bulk A)
    intro t
    unfold w
    rw [norm_smul,Complex.norm_I,one_mul]
    exact (Hs.norm_lower_le lo _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  have hg' : eLpNorm (dualEmbedding ∘ g) 2 (intervalMeasure s) ≤
      ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2) * |B| * η) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (.of_forall fun t => dualEmbedding_bound (g t)) 2).trans
        ((mul_le_mul_right hb _).trans ?_)
    rw [← ENNReal.ofReal_mul hc.le,mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_abs_self B) (by nlinarith only [hη,A.input.size.2]) (sq_nonneg _)
        (abs_nonneg _)) hc.le)
  rw [velocityCost,mul_assoc,add_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_right ((eLpNorm_sub_le
    (dualEmbedding.continuous.comp hg).aestronglyMeasurable hw.aestronglyMeasurable
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hg' hw')) _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (.of_forall fun t => (halfInverse_strong A M).bound t (velocityInput A t (g t))) _

theorem velocity_bulk {g : Time s → Y} {B : ℝ} (hg : Continuous g)
    (hb : eLpNorm g 2 (intervalMeasure s) ≤ ENNReal.ofReal (B*η^2)) :
    eLpNorm (fun t => velocity A M t (g t)) 2 (intervalMeasure s) ≤
      ENNReal.ofReal ((bulkCost K₀ + velocityCost K₀ B) * η) := by
  have hη := A.positive
  have hk := zero_lt_one.trans_le A.input.one
  have hc := velocityCost_nonneg A.input.one B
  have h₀ : 0 ≤ bulkCost K₀ := by unfold bulkCost GraphSource.fluxCost; positivity
  have hw := (Hs.physical half.1.le).continuous.comp (velocityCorrection_continuous A M hg)
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (eLpNorm_add_le (datumL2_continuous A).aestronglyMeasurable hw.aestronglyMeasurable
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (datumL2_bulk A)
        ((eLpNorm_mono fun _ => Hs.physical_norm_le _ _).trans (velocityCorrection_bulk A M hg hb)))

end Curvature.Optical.Bootstrap.GraphPair
