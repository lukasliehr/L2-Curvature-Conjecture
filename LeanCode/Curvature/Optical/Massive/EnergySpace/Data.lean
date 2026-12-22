import Curvature.Optical.Massive.EnergySpace.Transfer
import Curvature.Optical.Massive.EnergySpace.Metric
import Curvature.Optical.Massive.EnergySpace.Sums

/-!
# The energy of a constrained moving list

In `st:fm110-2:energy-space`, the spatial derivative is first
specified on coordinate directions. Its norm uses the actual
orthonormal directions. The cap uses the initial area graph
of the constrained list. Every size is independent of the
choice of representatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Euclidean (SliceGradient energy realSize)
open Sobolev (L2Class Hs Gradient axis)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    (F : Family C₀ h η s) (R : F.Bundle p q)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

def constant : Prop := ∀ t x, (R t).P x = (R (clock F 0)).P 0

def fixed (v : Base → Ambient p q) : Prop :=
  (R (clock F 0)).P 0 ∘ v =ᵐ[slab s] v

structure Data (v : Base → Ambient p q) where
  components : Components s v
  uniform : constant F R
  constraint : fixed F R v
  gradient : Base → Gradient 2 (Ambient p q)
  mem : MemLp gradient 2 (slab s)
  weak : (listShift F p q).Weak v gradient

def coefficient (C₀ : ℝ) (p q : ι → ℕ) := scale (4*C₀) (slots p q) * (4*C₀)

def cost (C₀ : ℝ) (p q : ι → ℕ) :=
  2 * changeCost (coefficient C₀ p q) (bound (4*C₀) p q (1/2))

theorem cost_pos (C₀ : ℝ) (p q : ι → ℕ) : 0 < cost C₀ p q := by
  unfold cost changeCost multiplier
  positivity

namespace Data
variable {F R} {v : Base → Ambient p q} (d : Data F R v)

include d in
theorem fixed : ∀ᵐ t ∂time s, ∀ᵐ x ∂volume,
    (R (clock F t)).P x (v (t,x)) = v (t,x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod d.constraint] with t ht
  filter_upwards [ht] with x hx
  rw [d.uniform]
  exact hx

theorem derivative_fixed :
    (R (clock F 0)).P 0 ∘ d.components.derivative =ᵐ[slab s] d.components.derivative :=
  (d.components.constraints F.time.1 _ d.constraint).1

theorem trace_fixed (t : Time s) :
    ∀ᵐ x ∂volume, (R t).P x (d.components.trace t x) = d.components.trace t x := by
  filter_upwards [(d.components.constraints F.time.1 _ d.constraint).2 t t.property] with x hx
  rw [d.uniform]
  exact hx

theorem trace_zero :
    ∀ᵐ x ∂volume, (R (clock F 0)).P x (d.components.trace 0 x) = d.components.trace 0 x := by
  filter_upwards [(d.components.constraints F.time.1 _ d.constraint).2 0
    (left_mem_Icc.mpr F.time.1.le)] with x hx
  rw [d.uniform]
  exact hx

def cap := (R (clock F 0)).size (1/2) ((R (clock F 0)).back (d.components.trace 0))

def size := eLpNorm d.components.derivative 2 (slab s) +
  eLpNorm (frame F d.gradient) 2 (slab s) + eLpNorm v 2 (slab s) + d.cap

theorem cap_bounds :
    realSize (1/2) (d.components.trace 0) ≤
      ENNReal.ofReal (bound (4*C₀) p q (1/2)) * d.cap ∧
    d.cap ≤ ENNReal.ofReal (bound (4*C₀) p q (1/2)) * realSize (1/2) (d.components.trace 0) := by
  let Q := R (clock F 0)
  have he : Q.forward (Q.back (d.components.trace 0)) = d.components.trace 0 :=
    Lp.ext ((Q.forward_back _).trans d.trace_zero)
  have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hh := Q.forward_size ht (Q.back (d.components.trace 0))
  rw [he] at hh
  exact ⟨hh,Q.back_size ht _⟩

theorem compare {u : RealEnergy s (Ambient p q)} (he : u.v =ᵐ[slab s] v) :
    u.size ≤ ENNReal.ofReal (changeCost (coefficient C₀ p q) (bound (4*C₀) p q (1/2))) * d.size ∧
    d.size ≤ ENNReal.ofReal (changeCost (coefficient C₀ p q) (bound (4*C₀) p q (1/2))) * u.size := by
  obtain ⟨h₁,h₂⟩ := bulk_transfer (listShift F p q) d.mem d.weak he
  obtain ⟨h₃,h₄⟩ := frame_size F d.gradient
  obtain ⟨ht,hv,_⟩ := d.components.agrees he
  rw [Sharp.RealEnergy.size,eLpNorm_congr_ae ht,eLpNorm_congr_ae he,
    hv (left_mem_Icc.mpr F.time.1.le)]
  exact comparison h₁ h₂ h₄ h₃ d.cap_bounds.1 d.cap_bounds.2

theorem lower : d.components.size ≤ ENNReal.ofReal (cost C₀ p q) * d.size := by
  obtain ⟨u,hu⟩ := (components_iff F.time.1).mpr ⟨d.components⟩
  rw [cost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact ((d.components.equivalent hu.symm).1.trans (d.compare hu.symm).1).trans
    (mul_le_mul_left (le_mul_of_one_le_left zero_le (by norm_num)) _)

theorem upper : d.size ≤ ENNReal.ofReal (cost C₀ p q) * d.components.size := by
  obtain ⟨u,hu⟩ := (components_iff F.time.1).mpr ⟨d.components⟩
  rw [cost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact (d.compare hu.symm).2.trans
    ((mul_le_mul_right (d.components.equivalent hu.symm).2 _).trans_eq (by ring))

theorem finite : d.size < ⊤ := by
  obtain ⟨u,hu⟩ := (components_iff F.time.1).mpr ⟨d.components⟩
  exact (d.compare hu.symm).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.size_finite)

end Data

theorem data_iff (hc : constant F R) (v : Base → Ambient p q) :
    Nonempty (Data F R v) ↔ fixed F R v ∧ Nonempty (Components s v) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.constraint,⟨d.components⟩⟩
  rintro ⟨hf,⟨d⟩⟩
  obtain ⟨w,hw,h⟩ := ((listShift F p q).iff_spatial d.mem).mpr ⟨d.section₁,d.spatial⟩
  exact ⟨⟨d,hc,hf,w,hw,h⟩⟩

end Curvature.Optical.Massive.EnergySpace
