import Curvature.Optical.Massive.FaceTraces.Uniform
import Curvature.Optical.Massive.FaceTraces.Inputs.Block
import Curvature.Optical.Massive.EnergySpace

/-!
# From a constrained component energy to corrected paths

A constant contraction reads the complex block from its ambient
real list. The restriction to the actual fibre can be any isometry.
The trace equality is literal in time and the cost depends only
on the orders of the ambient tensor summands.
-/

open Filter MeasureTheory Set TopologicalSpace Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m r B₀ c : ℝ} {D : Block W}
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} {F : Family C₀ h η s}
    {R : F.Bundle p q} {v : ℝ × X → Ambient p q}

def readCost (C₀ : ℝ) (p q : ι → ℕ) := 20 * (Inputs.cost * (20 * EnergySpace.cost C₀ p q))

theorem readCost_pos (C₀ : ℝ) (p q : ι → ℕ) : 0 < readCost C₀ p q := by
  have hc := Inputs.cost_one
  have he := EnergySpace.cost_pos C₀ p q
  unfold readCost
  positivity

theorem from_energy (χ : Cutoff) (d : EnergySpace.Data F R v) (J : Ambient p q →L[ℝ] W)
    (hJ : ‖J‖ ≤ 1) :
    ∃ U : Data s W (readCost C₀ p q * d.size.toReal),
      ∀ t, U.p t = J.compLpL 2 volume (d.components.trace t) := by
  obtain ⟨u,hu⟩ := (EnergySpace.components_iff F.time.1).mpr ⟨d.components⟩
  let w := EnergySpace.post J u
  let d' := EnergySpace.components w (EventuallyEq.rfl : w.v =ᵐ[Sharp.slab s] w.v)
  have hc := EnergySpace.cost_pos C₀ p q
  have he : Sharp.Euclidean.energy s w.v ≤
      ENNReal.ofReal (20 * EnergySpace.cost C₀ p q * d.size.toReal) := by
    have hu' := d.euclidean
    rw [Sharp.Euclidean.energy_of_ae hu] at hu'
    rw [Sharp.Euclidean.energy_of_ae (EventuallyEq.rfl : w.v =ᵐ[Sharp.slab s] w.v)]
    have hi : ENNReal.ofReal ‖J‖ ≤ 1 :=
      (ENNReal.ofReal_le_ofReal hJ).trans_eq ENNReal.ofReal_one
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal d.finite.ne,mul_assoc]
    exact (EnergySpace.map_size χ J u).trans
      (mul_le_mul' (mul_le_of_le_one_right' hi) hu')
  obtain ⟨U,hU,-⟩ := Inputs.block χ F.time.1 d' (by positivity) he
  have htrace := (d.components.agrees hu.symm).2.1
  unfold readCost
  rw [mul_assoc,mul_assoc Inputs.cost]
  refine ⟨U,fun t => (hU t).trans ?_⟩
  change (EnergySpace.post J u).value t = _
  rw [EnergySpace.post_value J u t.property,htrace t.property]

theorem Conclusion.energy {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z z' : CovectorData s b} {S : System F M Λ z}
    (hS : Conclusion S z' r) (χ : Cutoff)
    (d : EnergySpace.Data F R v) (J : Ambient p q →L[ℝ] W) (hJ : ‖J‖ ≤ 1) :
    ∃ U : Data s W (readCost C₀ p q * d.size.toReal),
      (∀ t, U.p t = J.compLpL 2 volume (d.components.trace t)) ∧
      Estimates S z' U (r * readCost C₀ p q * d.size.toReal) := by
  obtain ⟨U,hU⟩ := from_energy χ d J hJ
  rw [mul_assoc r]
  exact ⟨U,hU,hS.estimates (mul_nonneg (readCost_pos _ _ _).le ENNReal.toReal_nonneg) U⟩

end Curvature.Optical.Massive.FaceTraces
