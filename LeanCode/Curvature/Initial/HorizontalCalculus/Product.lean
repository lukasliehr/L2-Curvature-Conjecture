import Curvature.Initial.HorizontalCalculus.Basic

/-!
# A half-order factor times a negative half-order distribution

For (P3)(ii) in `st:fd062-2:products`, the test function is
the multiplier on H^(1/2). Its own norm is of order 3/2.
Bilinear duality produces an output distribution of order −3/2.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open PlanarMultipliers (constant constant_one secondCost test_second test_cost)
open Sobolev.Hs (bilinearDuality)
open ForcedStrip.Norms (testProduct testProduct_apply)

namespace Product

abbrev X := Horizontal (1/2)
abbrev Y := Horizontal (-(1/2))
abbrev Z := Horizontal (-(3/2))

def cost := constant * (PlanarMultipliers.embed + 2)

theorem one : 1 ≤ cost := one_le_mul_of_one_le_of_one_le constant_one
  (by unfold PlanarMultipliers.embed; exact one_le_two.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg))

def act (φ : CompactTest) : Action (⇑φ) (1/2) (constant * secondCost φ) :=
  Classical.choice (PlanarMultipliers.second (test_second φ) (by norm_num))

theorem act_bound (φ : CompactTest) (u : X) :
    ‖(act φ).op u‖ ≤ cost * ‖testMap (3/2) φ‖ * ‖u‖ := by
  refine ((act φ).estimate u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (test_cost φ) (zero_le_one.trans constant_one)

theorem act_ae (φ : CompactTest) (u : X) :
    ⇑(Hs.physical (by norm_num) ((act φ).op u)) =ᵐ[volume]
      (fun y => φ y * Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) u y) :=
  PlanarMultipliers.physical (by norm_num)
    ((act φ).positive (by norm_num) (PlanarMultipliers.represents (by norm_num) .rfl))

def applyTest (u : X) : CompactTest →ₗ[ℂ] X where
  toFun φ := (act φ).op u
  map_add' φ ψ := by
    apply Hs.physical_injective (by norm_num : (0:ℝ) ≤ 1/2)
    rw [map_add]
    apply Lp.ext
    refine (act_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [act_ae φ u,act_ae ψ u] with y h k
    change (φ y + ψ y) * _ = _ + _
    rw [h,k,add_mul]
  map_smul' c φ := by
    apply Hs.physical_injective (by norm_num : (0:ℝ) ≤ 1/2)
    rw [map_smul]
    apply Lp.ext
    refine (act_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [act_ae φ u] with y hy
    change (c * φ y) * _ = c * _
    rw [hy,mul_assoc]

def testFunctional (u : X) (v : Y) : CompactTest →ₗ[ℂ] ℂ :=
  (bilinearDuality (1/2) 2 v).toLinearMap.comp (applyTest u)

theorem test_bound (u : X) (v : Y) (φ : CompactTest) :
    ‖testFunctional u v φ‖ ≤ cost * ‖u‖ * ‖v‖ * ‖testMap (3/2) φ‖ := by
  refine ((bilinearDuality (1/2) 2 v).le_opNorm ((act φ).op u)).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_left (act_bound φ u) (norm_nonneg _)).trans_eq (by ring)

def value (u : X) (v : Y) : Z :=
  (bilinearDuality (3/2) 2).symm ((testFunctional u v).extendOfNorm (testMap (3/2)))

theorem value_norm (u : X) (v : Y) : ‖value u v‖ ≤ cost * ‖u‖ * ‖v‖ := by
  rw [value,LinearIsometryEquiv.norm_map]
  have hc := zero_lt_one.trans_le one
  exact LinearMap.opNorm_extendOfNorm_le (dense (3/2)) (by positivity) (test_bound u v)

theorem value_test (u : X) (v : Y) (φ : CompactTest) :
    (complexInjection (-(3/2)) (value u v)).val φ =
      bilinearDuality (1/2) 2 v ((act φ).op u) := by
  rw [complexInjection_apply,← Hs.bilinearDuality_action,value,
    LinearIsometryEquiv.apply_symm_apply]
  exact LinearMap.extendOfNorm_eq (dense (3/2)) ⟨_,test_bound u v⟩ φ

def linear : X →ₗ[ℂ] Y →ₗ[ℂ] Z where
  toFun u := {
    toFun := value u
    map_add' v w := by
      apply Sobolev.VectorDistribution.complexInjection_injective
      refine Subtype.ext (funext fun φ => ?_)
      rw [value_test,map_add,map_add]
      exact congrArg₂ (· + ·) (value_test u v φ).symm (value_test u w φ).symm
    map_smul' c v := by
      apply Sobolev.VectorDistribution.complexInjection_injective
      refine Subtype.ext (funext fun φ => ?_)
      rw [value_test,map_smul,map_smul,RingHom.id_apply]
      exact congrArg (c • ·) (value_test u v φ).symm }
  map_add' u w := by
    apply LinearMap.ext
    intro v
    change value (u+w) v = value u v + value w v
    apply Sobolev.VectorDistribution.complexInjection_injective
    refine Subtype.ext (funext fun φ => ?_)
    rw [value_test,map_add,map_add,map_add]
    exact congrArg₂ (· + ·) (value_test u v φ).symm (value_test w v φ).symm
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    change value (c • u) v = c • value u v
    apply Sobolev.VectorDistribution.complexInjection_injective
    refine Subtype.ext (funext fun φ => ?_)
    rw [value_test,map_smul,map_smul,map_smul]
    exact congrArg (c • ·) (value_test u v φ).symm

def op : X →L[ℂ] Y →L[ℂ] Z := linear.mkContinuous₂ cost value_norm

theorem distribution {f : Plane → ℂ} {u : X} (hf : ContDiff ℝ ∞ f)
    (hu : Represents f u) (v : Y) (φ : CompactTest) :
    (complexInjection (-(3/2)) (op u v)).val φ =
      (complexInjection (-(1/2)) v).val (testProduct f hf φ) := by
  have he : (act φ).op u = testMap (1/2) (testProduct f hf φ) := by
    apply Represents.unique ((act φ).positive (by norm_num) hu)
    rw [show ⇑φ * f = ⇑(testProduct f hf φ) by
      funext y; rw [Pi.mul_apply,testProduct_apply,mul_comm]]
    exact PlanarMultipliers.core_rep _ _
  rw [show op u v = value u v from rfl,value_test,he,complexInjection_apply,
    ← Hs.bilinearDuality_action]
  rfl

end Product

end Curvature.Initial.HorizontalCalculus
