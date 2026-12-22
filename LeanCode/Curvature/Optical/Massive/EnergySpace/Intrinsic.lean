import Curvature.Optical.Massive.EnergySpace.Fixed
import Curvature.Optical.Massive.EnergySpace.Lists
import Curvature.Optical.Massive.EnergySpace.Identification

/-!
# The norm and the domain from the weighted test equations

The input uses only the weak time equation, the weighted gradient
tests and the L² bounds. The initial trace and its area interpolation
size are then determined. All component sums include the empty family.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : Leaves C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)
    (R : (D.family hc).Bundle p q) (v : Base → Ambient p q)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

structure Intrinsic where
  constraint : fixed (D.family hc) R v
  dt : Base → Ambient p q
  dx : Base → Gradient 2 (Ambient p q)
  mem : MemLp v 2 (slab s)
  time_mem : MemLp dt 2 (slab s)
  space_mem : MemLp dx 2 (slab s)
  weak_time : Hodge.WeakTime s v dt
  weak_space : Weighted D v dx

namespace Intrinsic

variable {D hc R v} (hR : constant (D.family hc) R) (u : Intrinsic D hc R v)

def value : ℝ → L2Class 2 (Ambient p q) :=
  (u.weak_time.timeValue D.time.1 u.mem u.time_mem).choose

theorem timeValue : Hodge.TimeValue s v u.value :=
  (u.weak_time.timeValue D.time.1 u.mem u.time_mem).choose_spec

def cap := (R (clock (D.family hc) 0)).size (1/2)
  ((R (clock (D.family hc) 0)).back (u.value 0))

def size := eLpNorm v 2 (slab s) + eLpNorm u.dx 2 (slab s) + eLpNorm u.dt 2 (slab s) + u.cap

def read (d : Data (D.family hc) R v) : Intrinsic D hc R v :=
  ⟨d.constraint,d.components.derivative,frame (D.family hc) d.gradient,d.components.mem,
    d.components.derivative_mem,frame_mem _ d.mem,d.components.weak,
    (weighted_list D hc d.components.mem d.mem).mpr d.weak⟩

theorem agrees (d : Data (D.family hc) R v) :
    u.dx =ᵐ[slab s] frame (D.family hc) d.gradient ∧
    u.dt =ᵐ[slab s] d.components.derivative ∧
    EqOn u.value d.components.trace (Icc 0 s) ∧ u.size = d.size := by
  let f := read d
  have he (a : ι) := (u.weak_space a).unique (f.weak_space a)
    (part_mem u.space_mem a) (part_mem f.space_mem a)
  have hg : u.dx =ᵐ[slab s] frame (D.family hc) d.gradient := by
    filter_upwards [ae_all_iff.mpr he] with z hz
    exact PiLp.ext fun i => PiLp.ext fun a => congrArg
      (fun y : Gradient 2 (ListSpace (p a + q a)) => y i) (hz a)
  have ht : u.dt =ᵐ[slab s] d.components.derivative := by
    rw [Sharp.slab_open]
    exact Sobolev.HasWeakDeriv.unique u.weak_time d.components.weak
  have hv := u.timeValue.unique d.components.value D.time.1
  refine ⟨hg,ht,hv,?_⟩
  rw [size,Data.size,cap,Data.cap,hv D.initial,eLpNorm_congr_ae ht,eLpNorm_congr_ae hg]
  exact congrArg (· + d.cap) ((show ∀ a b c : ℝ≥0∞, a+b+c = c+b+a by intros; ac_rfl) _ _ _)

def data (hR : constant (D.family hc) R) : Data (D.family hc) R v :=
  Classical.choice (weighted_data D hc hR u.constraint u.mem u.space_mem u.weak_space
    u.time_mem u.weak_time)

include hR

theorem size_finite : u.size < ⊤ :=
  (u.agrees (u.data hR)).2.2.2.trans_lt (u.data hR).finite

theorem constrained :
    ∀ᵐ z ∂slab s, ∀ i, u.dx z i ∈ (R (clock (D.family hc) z.1)).fibre z.2 := by
  let d := u.data hR
  filter_upwards [(u.agrees d).1,frame_fixed _ R hR
    (covariant_fixed _ R hR u.constraint d.weak)] with z hz he
  rw [hz]
  exact he

theorem congr {v' : Base → Ambient p q} (u' : Intrinsic D hc R v')
    (he : v =ᵐ[slab s] v') : u.size = u'.size :=
  (u.agrees (u.data hR)).2.2.2.trans
    (((u.data hR).congr (u'.data hR) he).trans (u'.agrees (u'.data hR)).2.2.2.symm)

end Intrinsic

theorem intrinsic_iff (hR : constant (D.family hc) R) :
    Nonempty (Intrinsic D hc R v) ↔ fixed (D.family hc) R v ∧ Nonempty (Components s v) := by
  rw [← data_iff (D.family hc) R hR]
  exact ⟨fun ⟨u⟩ => ⟨u.data hR⟩,fun ⟨d⟩ => ⟨Intrinsic.read d⟩⟩

end Curvature.Optical.Massive.EnergySpace
