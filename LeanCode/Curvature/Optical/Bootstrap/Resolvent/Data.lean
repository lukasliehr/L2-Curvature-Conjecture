import Curvature.Optical.Bootstrap.Resolvent.Summands.Basic
import Curvature.Optical.Bootstrap.Resolvent.Bulk.Joint
import Curvature.Optical.Bootstrap.Blocks.Norms
import Curvature.Optical.Bootstrap.Low
import Curvature.Optical.Massive.FaceTraces.Inputs.Smooth

/-!
# A weak equation on one real summand

For `st:fd112-2:resolvent` work in the parallel component energies,
with the derivative direction first. The same bulk operator acts on
all inputs on a fixed face. Only the ordinary L² hypothesis enters for
the last datum. The stronger bound on the operator is separate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.FaceTraces.Inputs (grad)
open Massive.Besov (Bulk)
open Sobolev (Gradient HasWeakDeriv)
open Heat (Profiles)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {D : Massive.Block W} (S : Summand r Z D)

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

/-- Fourier sum in the unweighted parallel list. -/
def mixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Cutoff) (s : ℝ) (u : PlaneEvent → E) :=
  Xq C .two (restrict s u)

def gradient (A : SmallFace C p K₀ h η s) (F : PlaneEvent → Iᵣ) : PlaneEvent → Gᵣ :=
  grad A.setting (A.setting.n • F)

structure Input (F : PlaneEvent → Iᵣ) (z a b : PlaneEvent → Z) : Prop where
  smooth : ContDiffOn ℝ ∞ F (Planar.strip s)
  valid : ∀ x ∈ Planar.strip s, F x ∈ S.valid
  field : energy s F < ⊤
  potential : energy s z < ⊤
  error : mixed C s a < ⊤
  borel : AEStronglyMeasurable a (slab s)
  last : MemLp b 2 (slab s)
  equation : Hodge.WeakTime s z (fun x => S.contract (gradient A F x) - a x - b x)

structure Operator (S : Summand r Z D) (C : Cutoff) (s B : ℝ)
    (T : Slab s Z →L[ℝ] Slab s Gᵣ) : Prop where
  bound : ‖T‖ ≤ B
  fourier : ∀ b, mixed C s (T b) ≤ ENNReal.ofReal B * mixed C s b
  range : ∀ b, ∀ᵐ x ∂slab s, ∀ i, T b x i ∈ S.valid

structure Output {F : PlaneEvent → Iᵣ} {z a b : PlaneEvent → Z} (H : Input A S F z a b)
    (T : Slab s Z →L[ℝ] Slab s Gᵣ) (B : ℝ) (P G : PlaneEvent → Gᵣ) (d : Slab s Gᵣ) : Prop where
  primitive : StronglyMeasurable P
  error : StronglyMeasurable G
  primitive_valid : ∀ x i, P x i ∈ S.valid
  error_valid : ∀ x i, G x i ∈ S.valid
  weak : Hodge.WeakTime s P d
  mem : MemLp G 2 (slab s)
  equation : gradient A F =ᵐ[slab s] fun x => d x + G x + T (H.last.toLp b) x
  energy_le : energy s P ≤ ENNReal.ofReal B * energy s z
  mixed_le : mixed C s G ≤ ENNReal.ofReal B * (energy s z + energy s F + mixed C s a)

def Decomposes (B : ℝ) : Prop :=
  ∃ T, Operator S C s B T ∧ ∀ {F z a b} (H : Input A S F z a b),
    ∃ P G d, Output A S H T B P G d

variable {A S} {F : PlaneEvent → ListSpace r} {z a b : PlaneEvent → Z}

theorem mixed_energy (C : Cutoff) (hs : 0 < s) {u : PlaneEvent → Z} (hu : energy s u < ⊤) :
    mixed C s u ≤ ENNReal.ofReal (Massive.Arrays.bulkCost 1) * energy s u := by
  obtain ⟨d⟩ := (Massive.EnergySpace.components_iff hs).mp ((energy_finite_iff _).mp hu)
  have he := (Massive.EnergyProduct.spatial_bulk C zero_lt_one d.mem.1
    d.spatial.mem d.spatial.ae).2.2
  exact he.trans (mul_le_mul_right ((le_trans le_self_add le_self_add).trans
    (d.energy_bounds hs).1) _)

theorem mixed_toLp (C : Cutoff) {a : PlaneEvent → Z} (ha : MemLp a 2 (slab s)) :
    mixed C s (ha.toLp a) = mixed C s a :=
  (joint_Xq C _).symm.trans (joint_toLp_Xq C ha)

theorem Input.error_mem (H : Input A S F z a b) : MemLp a 2 (slab s) :=
  ⟨H.borel,(Blocks.slab_le C H.borel).trans_lt H.error⟩

theorem Input.field_mem (H : Input A S F z a b) : MemLp F 2 (slab s) := by
  obtain ⟨u,hu⟩ := (energy_finite_iff _).mp H.field
  exact u.v_mem.ae_eq hu.symm

theorem Input.weighted_mem (H : Input A S F z a b) : MemLp (A.setting.n • F) 2 (slab s) := by
  have hn : AEStronglyMeasurable A.setting.n (slab s) := by
    rw [Sharp.slab_closed]
    exact A.setting.n_smooth.continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  refine H.field_mem.mono (hn.smul H.field_mem.1) ?_
  filter_upwards [RaySup.mem_strip s] with x hx
  change ‖A.setting.n x • F x‖ ≤ ‖F x‖
  rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (A.lapse_value hx).1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.lapse_value hx).2

theorem Input.weighted_valid (H : Input A S F z a b) : ∀ x ∈ Planar.strip s, (A.setting.n • F) x ∈ S.valid :=
  fun x hx => S.valid.smul_mem _ (H.valid x hx)

/-- Capture the weak time derivative as a single bulk class. -/
theorem Input.derivative (H : Input A S F z a b) :
    ∃ d : Slab s Z, Hodge.WeakTime s z d ∧
      ∀ᵐ x ∂slab s, S.contract (gradient A F x) = d x + a x + b x := by
  obtain ⟨u⟩ := (Massive.EnergySpace.components_iff A.duration).mp
    ((energy_finite_iff _).mp H.potential)
  let d := u.derivative_mem.toLp u.derivative
  have hd : Hodge.WeakTime s z d := by
    refine HasWeakDeriv.congr u.weak EventuallyEq.rfl ?_
    rw [← Sharp.slab_open]
    exact u.derivative_mem.coeFn_toLp.symm
  refine ⟨d,hd,?_⟩
  have he := HasWeakDeriv.unique H.equation hd
  rw [← Sharp.slab_open] at he
  filter_upwards [he] with x hx
  rw [← hx]
  abel

end Curvature.Optical.Bootstrap.Resolvent
