import Curvature.Optical.Massive.FaceTraces.Lists

/-!
# Reading the included energy without losing its traces

The fibre adjoint is contractive and recovers the block exactly.
Its value on the continuous representative coincides with the
input list at every time after re-inclusion. This includes both
caps, even though membership was imposed only almost everywhere
on the slab.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sharp.Frame (Leaf)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Lists (q₁ q₂ incl₁ incl₂ proj₁ proj₂)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m r B₀ c : ℝ} {D : Block W}
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} {F : Family C₀ h η s}
    {v : ℝ × X → Ambient p q}

structure Encoding (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (p q : ι → ℕ) where
  incl : W →ₗᵢ[ℝ] Ambient p q
  proj : ∀ {K}, (L : Leaf K) → Projection L p q
  constant : ∀ {K} (L L' : Leaf K) x y, (proj L).P x = (proj L').P y
  range : ∀ {K} (L : Leaf K) x u, (proj L).P x u = u ↔ u ∈ Set.range incl

def first : Encoding W₁ (fun _ => 0) q₁ where
  incl := incl₁
  proj := proj₁
  constant _ _ _ _ := rfl
  range _ _ u := ⟨fun _ => Lists.incl₁_onto u,fun _ => rfl⟩

def second : Encoding W₂ (fun _ => 0) q₂ where
  incl := incl₂
  proj := proj₂
  constant _ _ _ _ := rfl
  range L x u := ⟨Lists.incl₂_onto L x u,by rintro ⟨w,rfl⟩; exact Lists.proj₂_fixed L x w⟩

namespace Encoding
variable (J : Encoding W p q)

def read : Ambient p q →L[ℝ] W := J.incl.toContinuousLinearMap.adjoint

omit [FiniteDimensional ℂ W] in
theorem read_bound : ‖J.read‖ ≤ 1 := by
  refine (ContinuousLinearMap.adjoint.norm_map _).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  exact (J.incl.norm_map w).le

omit [FiniteDimensional ℂ W] in
theorem read_incl (w : W) : J.read (J.incl w) = w :=
  DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self
    J.incl.toContinuousLinearMap).mp J.incl.norm_map) w

omit [FiniteDimensional ℂ W] in
theorem incl_read {K} (L : Leaf K) (x : X) (u : Ambient p q)
    (hu : (J.proj L).P x u = u) : J.incl (J.read u) = u := by
  obtain ⟨w,rfl⟩ := (J.range L x u).mp hu
  rw [J.read_incl]

abbrev bundle (F : Family C₀ h η s) : F.Bundle p q := fun t => J.proj (F.leaf t)

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem fixed (F : Family C₀ h η s) : EnergySpace.constant F (J.bundle F) :=
  fun _ _ => J.constant _ _ _ _

omit [FiniteDimensional ℂ W] in
theorem included_trace (d : EnergySpace.Data F (J.bundle F) v) (t : Time s) :
    (fun x => J.incl (J.read.compLpL 2 volume (d.components.trace t) x)) =ᵐ[volume]
      d.components.trace t := by
  filter_upwards [d.trace_fixed t,J.read.coeFn_compLpL (d.components.trace t)] with x he hh
  rw [hh]
  exact J.incl_read (F.leaf t) x _ he

theorem corrected {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z z' : CovectorData s b} {S : System F M Λ z}
    (hS : Conclusion S z' r) (χ : Cutoff)
    (d : EnergySpace.Data F (J.bundle F) v) :
    ∃ U : Data s W (readCost C₀ p q * d.size.toReal),
      (∀ t, U.p t = J.read.compLpL 2 volume (d.components.trace t)) ∧
      (∀ t, (fun x => J.incl (U.p t x)) =ᵐ[volume] d.components.trace t) ∧
      Estimates S z' U (r * readCost C₀ p q * d.size.toReal) := by
  obtain ⟨U,hU,he⟩ := hS.energy χ d J.read J.read_bound
  exact ⟨U,hU,fun t => by rw [hU]; exact J.included_trace d t,he⟩

end Encoding
end Curvature.Optical.Massive.FaceTraces
