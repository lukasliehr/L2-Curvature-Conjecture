import Curvature.Optical.Bootstrap.Resolvent.Products.Linear

/-!
# Lapse and constant maps in the two real decompositions

For `st:fd112-2:torsion` and `st:fd112-2:shear` the multiplier
bound uses only the chosen small face. No finite-energy assumption
enters the action of the lapse on the bulk Fourier space.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open Massive.EnergyProduct (restrict)

variable {s η B : ℝ} {V Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem energy_linear (C : Cutoff) (D : V →L[ℝ] Y) {f : PlaneEvent → V}
    (hf : energy s f ≤ ENNReal.ofReal (B*η)) :
    energy s (D ∘ f) ≤ ENNReal.ofReal (20 * ‖D‖ * B * η) := by
  refine (Low.energy_map C D (hf.trans_lt ENNReal.ofReal_lt_top)).trans
    ((mul_le_mul_right hf _).trans_eq ?_)
  rw [mul_assoc (20*‖D‖),ENNReal.ofReal_mul (by positivity : 0 ≤ 20 * ‖D‖),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),ENNReal.ofReal_ofNat]

theorem mixed_linear (C : Cutoff) (D : V →L[ℝ] Y) {f : PlaneEvent → V}
    (hf : mixed C s f ≤ ENNReal.ofReal (B*η)) :
    mixed C s (D ∘ f) ≤ ENNReal.ofReal (‖D‖ * B * η) := by
  rw [mul_assoc,ENNReal.ofReal_mul (norm_nonneg D)]
  exact (mixed_map C s D f).trans (mul_le_mul_right hf _)

def lapseCost (K₀ : ℝ) := Massive.Multiplier.cost * SmallFace.coeffBound K₀

theorem lapseCost_pos (K₀ : ℝ) : 0 < lapseCost K₀ :=
  mul_pos Massive.Multiplier.cost_pos (by unfold SmallFace.coeffBound; positivity)

theorem lapseCost_nonneg (K₀ : ℝ) : 0 ≤ lapseCost K₀ := (lapseCost_pos K₀).le

variable {C : Cutoff} {p : Profiles} {K₀ h : ℝ} (A : SmallFace C p K₀ h η s)

theorem mixed_lapse (f : PlaneEvent → V) :
    mixed C s (A.setting.n • f) ≤ ENNReal.ofReal (lapseCost K₀) * mixed C s f := by
  rw [lapseCost,ENNReal.ofReal_mul Massive.Multiplier.cost_pos.le]
  exact A.lapse_product (restrict s f)

theorem mixed_lapse_bound {f : PlaneEvent → V} (hf : mixed C s f ≤ ENNReal.ofReal B) :
    mixed C s (A.setting.n • f) ≤ ENNReal.ofReal (lapseCost K₀ * B) := by
  rw [ENNReal.ofReal_mul (lapseCost_nonneg _)]
  exact (mixed_lapse A f).trans (mul_le_mul_right hf _)

end Curvature.Optical.Bootstrap.Resolvent
