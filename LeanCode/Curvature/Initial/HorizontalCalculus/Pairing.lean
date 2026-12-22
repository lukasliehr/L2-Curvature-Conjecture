import Curvature.Initial.HorizontalCalculus.Rows
import Curvature.Initial.HorizontalCalculus.Product
import Curvature.Initial.HorizontalCalculus.Weights

/-!
# Complete metric contractions on a single leaf

Part (P3)(ii) of `st:fd062-2:products`. Sum the metric rows on
the first argument before pairing with each component of the
distribution. The pairing is complex bilinear.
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

open ForcedStrip.Leaf (DotMap pairing dotRow dot)
open ForcedStrip.Norms (testProduct testProduct_apply)
open Sobolev.VectorDistribution (evaluate)

namespace Pairing

variable {ι : Type*} [Fintype ι] {D : ℝ} {a : ι → ι → Scalar}
    (m : ∀ j i, Mult (a j i) (1/2) D)

abbrev Positive (ι : Type*) := Row ι (1/2)
abbrev Negative (ι : Type*) := Row ι (-(1/2))

def value (u : Positive ι) (v : Negative ι) : Product.Z :=
  ∑ j, Product.op (Rows.apply (m j) u) (v j)

theorem bound (u : Positive ι) (v : Negative ι) :
    ‖value m u v‖ ≤ Product.cost * D * total u * total v := by
  refine (norm_sum_le ..).trans ?_
  change _ ≤ Product.cost * D * total u * ∑ i, ‖v i‖
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (Product.value_norm _ _).trans ?_
  rw [mul_assoc Product.cost D]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Rows.bound (m j) u) (zero_le_one.trans Product.one))
    (norm_nonneg _)

def linear : Positive ι →ₗ[ℂ] Negative ι →ₗ[ℂ] Product.Z where
  toFun u := {
    toFun := value m u
    map_add' v w := by simp only [value,Pi.add_apply,map_add,Finset.sum_add_distrib]
    map_smul' c v := by simp only [value,Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply] }
  map_add' u w := by
    ext1 v
    change value m (u+w) v = value m u v + value m w v
    simp only [value,map_add,add_apply,Finset.sum_add_distrib]
  map_smul' c u := by
    ext1 v
    change value m (c • u) v = c • value m u v
    simp only [value,map_smul,smul_apply,Finset.smul_sum]

def op (hd : 0 ≤ D) : Positive ι →L[ℂ] Negative ι →L[ℂ] Product.Z :=
  (linear m).mkContinuous₂ (Product.cost * D * (Fintype.card ι : ℝ)^2) fun u v => by
    have hc := zero_le_one.trans Product.one
    refine (bound m u v).trans ?_
    have he := mul_le_mul_of_nonneg_left (total_le u) (mul_nonneg hc hd)
    exact (mul_le_mul he (total_le v) (total_nonneg v) (by positivity)).trans_eq (by ring)

theorem acts (hd : 0 ≤ D) {u : ι → Scalar} {U : Positive ι} (hu : Charts u U) (v : Negative ι) :
    Acts (fun j y => ∑ i, a j i y * u i y) v (op m hd U v) := by
  let z := fun j y => ∑ i, a j i y * u i y
  have hc (j) : ContDiff ℝ ∞ (z j) :=
    ContDiff.sum fun i _ => (m j i).smooth.mul (hu.1 i)
  intro φ
  refine ⟨fun j => testProduct _ (hc j) φ,fun j y => ?_,?_⟩
  · rw [testProduct_apply,mul_comm]
  change evaluate (-(3/2)) φ (∑ j, Product.op (Rows.apply (m j) U) (v j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    Product.distribution (hc j) (Rows.smooth (m j) hu) (v j) φ

end Pairing

def pairCost (C : ℝ) (r t : ℕ) := Product.cost * C^(r+t)

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {r t : ℕ}

include h in
private theorem paired_aux {CL b c : ℝ} (hc : pairCost C r t ≤ CL)
    (hb : b = -(1/2)) (hc' : c = -(3/2)) :
    ∃ T : Row (Slot r t) (1/2) →L[ℂ] Row (Slot r t) b →L[ℂ] Horizontal c,
      (∀ U V, ‖T U V‖ₑ ≤ ENNReal.ofReal CL * rowSize U * rowSize V) ∧
      (∀ {u : Slot r t → Scalar} {U}, Charts u U → ∀ V, Acts (dotRow g F w s u) V (T U V)) ∧
      (∀ {u v : Slot r t → Scalar} {U V}, Charts u U → Charts v V →
        Represents (fun y => dot (g (F.X w (s,y))) (fun i => u i y) (fun i => v i y)) (T U V)) := by
  subst b c
  let a (j i : Slot r t) (y : Plane) := pairing (g (F.X w (s,y))) i j
  have hm (j i) : Mult (a j i) (1/2) (C^(r+t)) :=
    pair_weight h (by norm_num) _ _
  have hd := pow_nonneg (zero_le_one.trans h.one) (r+t)
  have he {u : Slot r t → Scalar} {U : Pairing.Positive (Slot r t)} (hu : Charts u U)
      (v : Pairing.Negative (Slot r t)) :
      Acts (dotRow g F w s u) v (Pairing.op hm hd U v) :=
    Pairing.acts hm hd hu v
  refine ⟨Pairing.op hm hd,?_,fun hu => he hu,?_⟩
  · intro U V
    rw [row_eq,row_eq,← ofReal_norm,← ENNReal.ofReal_mul' (total_nonneg _),
      ← ENNReal.ofReal_mul' (total_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((Pairing.bound hm U V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (total_nonneg U)) (total_nonneg V)))
  · intro u v U V hu hv
    exact (he hu V).agrees hv fun j => continuous_finsetSum _ fun i _ =>
      (hm j i).smooth.continuous.mul (hu.1 i).continuous

include h in
theorem paired {CL : ℝ} (hc : pairCost C r t ≤ CL) :
    Nonempty (DotMap CL g F w s r t) := by
  obtain ⟨T,ht,he,hs⟩ := paired_aux h hc
    (by ring : (-1/2:ℝ) = -(1/2)) (by ring : (-3/2:ℝ) = -(3/2))
  exact ⟨T,ht,he,hs⟩

end Curvature.Initial.HorizontalCalculus
