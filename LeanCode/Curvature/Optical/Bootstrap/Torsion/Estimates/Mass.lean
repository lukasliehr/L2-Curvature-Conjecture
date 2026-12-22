import Curvature.Optical.Bootstrap.Torsion.Rows.Maps
import Curvature.Optical.Bootstrap.Resolvent.Comparison
import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Mass

/-!
# Recovering the mass from the scalar-pair equation

In `st:fd112-2:torsion`, the weak time derivative of the reflected
potential is unique on the open slab. This gives membership of the
last datum in product L² before the resolvent is applied. The lapse
lower bound then recovers the unweighted mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X Cutoff slab)
open Sharp.Euclidean (energy energy_finite_iff)
open Heat (Profiles)
open Resolvent (pairEnergy energyCost mixed)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem reflect_involution (x : X) : reflect (reflect x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [reflect_zero,reflect_one]

def reflection : X ≃ₗᵢ[ℝ] X where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involution
  right_inv := reflect_involution
  map_add' := map_add reflect
  map_smul' := map_smul reflect
  norm_map' := reflect_norm

theorem potential {W : PlaneEvent → X} (hw : pairEnergy A W ≤ ENNReal.ofReal (B*η)) :
    energy s (reflect ∘ W) ≤ ENNReal.ofReal (energyCost K₀ * B * η) := by
  have hc := zero_le_one.trans (Resolvent.energyCost_one K₀)
  rw [mul_assoc,ENNReal.ofReal_mul hc]
  exact (Resolvent.energy_isometry reflection W).trans_le
    ((Resolvent.pair_comparison A W).1.trans (mul_le_mul_right hw _))

def last (z : PlaneEvent) := massSlot (A.setting.n z * A.mass z / 2)

theorem last_mem {z f a : PlaneEvent → X} (hz : energy s z < ⊤)
    (hf : MemLp f 2 (slab s)) (ha : MemLp a 2 (slab s))
    (hw : Hodge.WeakTime s z (fun x => f x - a x - last A x)) :
    MemLp (last A) 2 (slab s) := by
  obtain ⟨u⟩ := (Massive.EnergySpace.components_iff A.duration).mp ((energy_finite_iff z).mp hz)
  have hd := Sobolev.HasWeakDeriv.unique hw u.weak
  rw [← Sharp.slab_open] at hd
  refine ((hf.sub ha).sub u.derivative_mem).ae_eq ?_
  filter_upwards [hd] with x hx
  rw [Pi.sub_apply,Pi.sub_apply,← hx,sub_sub_cancel]

theorem mass_mem (hb : MemLp (last A) 2 (slab s)) : MemLp A.mass 2 (slab s) := by
  have hm : AEStronglyMeasurable A.mass (slab s) := by
    rw [Sharp.slab_open]
    exact A.mass_weak.source.aestronglyMeasurable
  refine hb.of_le_mul (c := 4) hm ?_
  filter_upwards [RaySup.mem_strip s] with z hz
  have hn := (A.lapse_value hz).1
  rw [last,massSlot_norm,norm_div,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hn)]
  linarith only [mul_le_mul_of_nonneg_right hn (norm_nonneg (A.mass z))]

end Curvature.Optical.Bootstrap.Torsion
