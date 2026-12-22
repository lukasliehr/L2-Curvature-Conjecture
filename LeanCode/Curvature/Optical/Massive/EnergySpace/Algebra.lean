import Curvature.Optical.Massive.EnergySpace.Lists
import Curvature.Interpolation.Lower

/-!
# Linearity of the weighted tests and the area cap seminorm

The weak equations are linear in the real component lists. Real
scalars also act on each entry of a split complex list.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open Heat.Parameter (Time)

variable {s C₀ h η K : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : Leaves C₀ h η s E M} {v v' : Base → Ambient p q} {w w' : Base → Gradient 2 (Ambient p q)}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

theorem Weighted.add (h : Weighted D v w) (h' : Weighted D v' w') :
    Weighted D (v+v') (w+w') := by
  intro a Z
  obtain ⟨hi,hj,he⟩ := h a Z
  obtain ⟨hi',hj',he'⟩ := h' a Z
  have ha (z) : part (w+w') a z = part w a z + part w' a z := rfl
  have hb (z) : (read p q a ∘ (v+v')) z = (read p q a ∘ v) z + (read p q a ∘ v') z := rfl
  simp only [ha,hb,inner_add_right,smul_add]
  exact ⟨hi.add hi',hj.add hj',by rw [integral_add hi hi',integral_add hj hj',he,he']⟩

theorem Weighted.smul (h : Weighted D v w) (c : ℝ) :
    Weighted D (c • v) (c • w) := by
  intro a Z
  obtain ⟨hi,hj,he⟩ := h a Z
  have ha (z) : part (c • w) a z = c • part w a z := rfl
  have hb (z) : (read p q a ∘ (c • v)) z = c • (read p q a ∘ v) z := rfl
  simp only [ha,hb,inner_smul_right_eq_smul,smul_eq_mul]
  have hh (x y : ℝ) : x * (c * y) = c * (x * y) := by ring
  simp only [hh]
  exact ⟨hi.const_mul c,hj.const_mul c,by
    simp only [smul_eq_mul] at he
    rw [integral_const_mul,integral_const_mul,he]⟩

variable {L : Leaf K} (Q : Projection L p q)

theorem half_add (u v : Q.Pivot) :
    Q.size (1/2) (u+v) ≤ Q.size (1/2) u + Q.size (1/2) v := by
  rw [Q.size_interior Sharp.PlaneSobolev.half_range,
    Q.size_interior Sharp.PlaneSobolev.half_range,Q.size_interior Sharp.PlaneSobolev.half_range]
  unfold Sums.fixedSize
  exact Curvature.Interpolation.Pair.size_add _ _
    (Curvature.Interpolation.Pair.mem_inclusion _ _) (Curvature.Interpolation.Pair.mem_inclusion _ _)

theorem half_smul (c : ℝ) (u : Q.Pivot) :
    Q.size (1/2) (c • u) = ‖c‖ₑ * Q.size (1/2) u := by
  rw [Q.size_interior Sharp.PlaneSobolev.half_range,
    Q.size_interior Sharp.PlaneSobolev.half_range]
  unfold Sums.fixedSize
  exact Curvature.Interpolation.Pair.size_smul _ _
    (Curvature.Interpolation.Pair.mem_inclusion _ _) _

end Curvature.Optical.Massive.EnergySpace
