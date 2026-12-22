import Curvature.Optical.Massive.EnergySpace.Intrinsic
import Curvature.Optical.Massive.EnergySpace.Algebra

/-!
# Norm laws on the L² classes

The size is independent of every witness by `Intrinsic.congr`.
Use the uniqueness of the weak time trace for the remaining
linearity at the initial cap.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Intrinsic

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : Leaves C₀ h η s E M} {hc : h + η ≤ (2*C₀)⁻¹}
    {R : (D.family hc).Bundle p q} {v v' : Base → Ambient p q}
    (u : Intrinsic D hc R v) (u' : Intrinsic D hc R v')

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def add : Intrinsic D hc R (v+v') where
  constraint := by
    refine EventuallyEq.trans ?_ (u.constraint.add u'.constraint)
    exact .of_forall fun z => map_add _ _ _
  dt := u.dt + u'.dt
  dx := u.dx + u'.dx
  mem := u.mem.add u'.mem
  time_mem := u.time_mem.add u'.time_mem
  space_mem := u.space_mem.add u'.space_mem
  weak_time := HasWeakDeriv.add u.weak_time u'.weak_time
  weak_space := u.weak_space.add u'.weak_space

def smul (c : ℝ) : Intrinsic D hc R (c • v) where
  constraint := by
    filter_upwards [u.constraint] with z hz
    exact (map_smul _ c (v z)).trans (congrArg (c • ·) hz)
  dt := c • u.dt
  dx := c • u.dx
  mem := u.mem.const_smul c
  time_mem := u.time_mem.const_smul c
  space_mem := u.space_mem.const_smul c
  weak_time := HasWeakDeriv.smul u.weak_time c
  weak_space := u.weak_space.smul c

theorem value_add : (u.add u').value 0 = u.value 0 + u'.value 0 := by
  have hh : Hodge.TimeValue s (v+v') (u.value + u'.value) := by
    refine ⟨u.timeValue.continuous.add u'.timeValue.continuous,?_⟩
    filter_upwards [u.timeValue.ae,u'.timeValue.ae] with t ht ht'
    exact (Lp.coeFn_add _ _).trans (ht.add ht')
  exact (u.add u').timeValue.unique hh D.time.1 D.initial

theorem value_smul (c : ℝ) : (u.smul c).value 0 = c • u.value 0 := by
  have hh : Hodge.TimeValue s (c • v) (c • u.value) := by
    refine ⟨continuousOn_const.smul u.timeValue.continuous,?_⟩
    filter_upwards [u.timeValue.ae] with t ht
    exact (Lp.coeFn_smul c _).trans (ht.mono fun _ hx => congrArg (c • ·) hx)
  exact (u.smul c).timeValue.unique hh D.time.1 D.initial

theorem size_add : (u.add u').size ≤ u.size + u'.size := by
  have hh : (u.add u').cap ≤ u.cap + u'.cap := by
    rw [cap,cap,cap,value_add,map_add]
    exact half_add _ _ _
  have h₂ := (by norm_num : (1:ℝ≥0∞) ≤ 2)
  exact (add_le_add (add_le_add (add_le_add (eLpNorm_add_le u.mem.1 u'.mem.1 h₂)
    (eLpNorm_add_le u.space_mem.1 u'.space_mem.1 h₂))
    (eLpNorm_add_le u.time_mem.1 u'.time_mem.1 h₂)) hh).trans_eq (by unfold size; ac_rfl)

theorem size_smul (c : ℝ) : (u.smul c).size = ‖c‖ₑ * u.size := by
  have hh : (u.smul c).cap = ‖c‖ₑ * u.cap := by
    rw [cap,cap,value_smul,map_smul]
    exact half_smul _ _ _
  change eLpNorm (c • v) 2 (slab s) + eLpNorm (c • u.dx) 2 (slab s) +
    eLpNorm (c • u.dt) 2 (slab s) + (u.smul c).cap = _
  rw [size,eLpNorm_const_smul,eLpNorm_const_smul,eLpNorm_const_smul,hh]
  ring

theorem separated (h : u.size = 0) : v =ᵐ[slab s] 0 := by
  have hh : eLpNorm v 2 (slab s) ≤ u.size :=
    le_self_add.trans (le_self_add.trans le_self_add)
  exact (eLpNorm_eq_zero_iff u.mem.1 two_ne_zero).mp (le_bot_iff.mp (hh.trans_eq h))

end Curvature.Optical.Massive.EnergySpace.Intrinsic
