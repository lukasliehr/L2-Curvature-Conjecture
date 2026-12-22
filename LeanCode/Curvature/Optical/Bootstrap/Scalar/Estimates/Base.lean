import Curvature.Optical.Bootstrap.Scalar.Acceleration.Lists
import Curvature.Optical.Bootstrap.Resolvent.Optical.Fields
import Curvature.Optical.Bootstrap.Resolvent.Products

/-!
# Energy of the acceleration primitive

Step 3 of `st:fd112-2:scalar`. Use the same fixed component map
on the potential at every time. The derivative index is read first
by the isometry of the complete two-tensor list.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open Resolvent (gradientWords energy_isometry energy_linear)
open Low (flat flat_pos)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} (A : SmallFace C p K₀ h η s)
    {w : PlaneEvent → X}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

theorem add_bound {a b k : ℝ} {x y : ℝ≥0∞}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hx : x ≤ ENNReal.ofReal (a*k)) (hy : y ≤ ENNReal.ofReal (b*k)) :
    x + y ≤ ENNReal.ofReal ((a+b)*k) := by
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg ha hk) (mul_nonneg hb hk)]
  exact add_le_add hx hy

private theorem difference {a b : ℝ} {f g : PlaneEvent → ListSpace 2}
    (hs : 0 < s) (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : energy s f ≤ ENNReal.ofReal (a*η)) (hg : energy s g ≤ ENNReal.ofReal (b*η)) :
    energy s (f-g) ≤ ENNReal.ofReal (2*(a+b)*η) := by
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact (Low.energy_sub hs (hf.trans_lt ENNReal.ofReal_lt_top)
    (hg.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right (add_bound ha hb hη hf hg) _)

def negHalf : ListSpace 2 →L[ℝ] ListSpace 2 := -(1/2:ℝ) • ContinuousLinearMap.id ℝ _

def baseCost (K₀ : ℝ) := 2 * (flat K₀ 2 + 20 * ‖negHalf‖ * flat K₀ 2)

theorem baseCost_nonneg (K₀ : ℝ) : 0 ≤ baseCost K₀ := by
  have hh := flat_pos K₀ 2
  unfold baseCost
  positivity

theorem base_energy : energy s (base A) ≤ ENNReal.ofReal (baseCost K₀ * η) := by
  have hk := A.flat_size (CutTrace.kP_smooth A.setting) A.kP
  have hc := energy_linear C negHalf A.chi_flat
  have he : base A = A.setting.list A.setting.kP - negHalf ∘ A.setting.list A.setting.χ := by
    funext z
    simp only [base,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,negHalf,
      smul_apply,ContinuousLinearMap.id_apply,neg_smul,sub_neg_eq_add]
  rw [he]
  have hh := flat_pos K₀ 2
  exact difference A.duration A.positive.le hh.le (by positivity) hk hc

def halfRotation : X →L[ℝ] ListSpace 2 := (1/2:ℝ) • rotation

def primitiveCost (K₀ B : ℝ) := 2 * (baseCost K₀ + 20 * ‖halfRotation‖ * |B|)

theorem primitiveCost_nonneg (K₀ B : ℝ) : 0 ≤ primitiveCost K₀ B := by
  have hh := baseCost_nonneg K₀
  unfold primitiveCost
  positivity

theorem primitive_energy (hw : energy s w ≤ ENNReal.ofReal (B*η)) :
    energy s (primitive A w) ≤ ENNReal.ofReal (primitiveCost K₀ B * η) := by
  have hr := energy_linear C halfRotation
    (hw.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self B) A.positive.le)))
  have hh := difference A.duration A.positive.le (baseCost_nonneg K₀) (by positivity)
    (base_energy A) hr
  exact (energy_isometry (s := s) (gradientWords 1).symm
    (base A - halfRotation ∘ w)).trans_le hh

end Curvature.Optical.Bootstrap.Scalar
