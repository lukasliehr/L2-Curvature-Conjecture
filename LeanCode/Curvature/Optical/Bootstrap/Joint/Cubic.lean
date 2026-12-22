import Curvature.Optical.Bootstrap.Joint.Coefficients.Energy
import Curvature.Optical.Bootstrap.Joint.Mass
import Curvature.Optical.Bootstrap.Joint.Trace
import Curvature.Optical.Bootstrap.Resolvent.Products

/-!
# Bulk inputs to the cubic products

Step 3 of `st:fd112-2:mass`. Use the real product estimate on the
two second forms and the covectors. The differentiated lapse enters
through its weighted product bound. The common constant includes
the numerical coefficients in the quadratic scalar of the mass row.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Cubic

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Integrated (term)
open Resolvent (mixed mixed_add mixed_sub mixed_smul mixed_product mixed_dn
  productCost productCost_nonneg dnCost)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

local notation "One" => ListSpace 1
local notation "Two" => ListSpace 2
local notation "dot₁" => (innerSL ℝ : One →L[ℝ] One →L[ℝ] ℝ)
local notation "dot₂" => (innerSL ℝ : Two →L[ℝ] Two →L[ℝ] ℝ)

def cost (K₀ : ℝ) :=
  let k := Coefficients.cost K₀
  max 1 (max (dnCost K₀ (WeakRay.tensor 1) k)
    (max (productCost (WeakRay.tensor 1) k k)
      (max (productCost Mass.scale k k)
        (max (productCost dot₂ k k)
          (max (8 * productCost dot₁ k k) (productCost dot₂ k k + productCost Mass.product k k))))))

theorem cost_pos (K₀ : ℝ) : 0 < cost K₀ := zero_lt_one.trans_le (le_max_left _ _)

private theorem prices (K₀ : ℝ) :
    let k := Coefficients.cost K₀
    1 ≤ cost K₀ ∧ dnCost K₀ (WeakRay.tensor 1) k ≤ cost K₀ ∧
      productCost (WeakRay.tensor 1) k k ≤ cost K₀ ∧ productCost Mass.scale k k ≤ cost K₀ ∧
      productCost dot₂ k k ≤ cost K₀ ∧ 8 * productCost dot₁ k k ≤ cost K₀ ∧
      productCost dot₂ k k + productCost Mass.product k k ≤ cost K₀ := by
  simpa only [cost,max_le_iff] using le_refl (cost K₀)

private theorem bound {B : ℝ} {a : ℝ≥0∞} (hb : B ≤ cost K₀)
    (ha : a ≤ ENNReal.ofReal (B * η^2)) : a ≤ ENNReal.ofReal (cost K₀ * η^2) :=
  ha.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))

theorem dnZeta : mixed C s (Mass.dnZeta A) ≤ ENNReal.ofReal (cost K₀ * η^2) :=
  bound (prices K₀).2.1 (mixed_dn A (WeakRay.tensor 1) (Coefficients.zeta_energy A))

theorem zetaSquare : mixed C s (Mass.zetaSquare A) ≤ ENNReal.ofReal (cost K₀ * η^2) :=
  bound (prices K₀).2.2.1
    (mixed_product A (WeakRay.tensor 1) (Coefficients.zeta_energy A) (Coefficients.zeta_energy A))

theorem tauBarH : mixed C s (Mass.tauBarH A) ≤ ENNReal.ofReal (cost K₀ * η^2) :=
  bound (prices K₀).2.2.2.1
    (mixed_product A Mass.scale (Coefficients.tauBar_energy A) (Coefficients.H_energy A))

theorem hatPair : mixed C s (Mass.hatPair A) ≤ ENNReal.ofReal (cost K₀ * η^2) :=
  bound (prices K₀).2.2.2.2.1
    (mixed_product A dot₂ (Coefficients.H_energy A) (Coefficients.HBar_energy A))

private theorem combine {x y z : PlaneEvent → ℝ} {B : ℝ≥0∞}
    (hx : mixed C s x ≤ B) (hy : mixed C s y ≤ B) (hz : mixed C s z ≤ B) :
    mixed C s ((2:ℝ) • x + (4:ℝ) • y - (2:ℝ) • z) ≤ 8*B := by
  have h₁ := (mixed_smul C s 2 x).trans (mul_le_mul_right hx _)
  have h₂ := (mixed_smul C s 4 y).trans (mul_le_mul_right hy _)
  have h₃ := (mixed_smul C s 2 z).trans (mul_le_mul_right hz _)
  refine (mixed_sub C s _ _).trans ((add_le_add
    ((mixed_add C s _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  norm_num
  ring

theorem quadratic : mixed C s (Mass.quadratic A) ≤ ENNReal.ofReal (cost K₀ * η^2) := by
  have h₁ := mixed_product A dot₁ (Coefficients.kappa_energy A) (Coefficients.kappa_energy A)
  have h₂ := mixed_product A dot₁ (Coefficients.kappa_energy A) (Coefficients.zeta_energy A)
  have h₃ := mixed_product A dot₁ (Coefficients.kappaZeta_energy A) (Coefficients.v_energy A)
  refine bound (prices K₀).2.2.2.2.2.1 ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact combine h₁ h₂ h₃

theorem trace : mixed C s (Trace.quadratic A) ≤ ENNReal.ofReal (cost K₀ * η^2) := by
  have h₁ := mixed_product A dot₂ (Coefficients.H_energy A) (Coefficients.H_energy A)
  have h₂ := mixed_product A Mass.product (Coefficients.tau_energy A) (Coefficients.tau_energy A)
  have he : Trace.quadratic A = term dot₂ (A.setting.list A.H) (A.setting.list A.H) -
      (1/2:ℝ) • term Mass.product A.tau A.tau := by
    funext z
    rw [Trace.quadratic,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,term,term,Mass.product_apply]
    exact congrArg (⟪A.setting.list A.H z,A.setting.list A.H z⟫_ℝ - ·) (by ring)
  refine bound (prices K₀).2.2.2.2.2.2 ?_
  rw [he,add_mul,ENNReal.ofReal_add
    (mul_nonneg (productCost_nonneg _ _ _) (sq_nonneg _))
    (mul_nonneg (productCost_nonneg _ _ _) (sq_nonneg _))]
  refine (mixed_sub _ _ _ _).trans (add_le_add h₁ ((mixed_smul _ _ _ _).trans ?_))
  exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (by norm_num))).trans h₂

end Curvature.Optical.Bootstrap.Joint.Cubic
