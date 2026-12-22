import Curvature.Optical.Massive.EnergySpace.Result

/-!
# Spatial recovery with no time derivative

The constrained weak weighted gradient agrees almost everywhere
with the same fixed-slice graph gradient. This assertion requires
only the two bulk bounds, independently of the trace construction.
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
    (R : (D.family hc).Bundle p q)
    {v : Base → Ambient p q} {w : Base → Gradient 2 (Ambient p q)}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

theorem unframe_weak (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s)) (hh : Weighted D v w) :
    (listShift (D.family hc) p q).Weak v (unframe (D.family hc) w) := by
  refine (weighted_list D hc hv (unframe_mem _ hw)).mp ?_
  intro a
  exact (hh a).congr EventuallyEq.rfl
    ((frame_unframe_ae (D.family hc) w).symm.mono fun z hz => PiLp.ext fun i =>
      congrArg (fun y : Gradient 2 (Ambient p q) => y i a) hz)

theorem weighted_fixed (hR : constant (D.family hc) R)
    (hf : fixed (D.family hc) R v) (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (hh : Weighted D v w) :
    ∀ᵐ z ∂slab s, ∀ i, w z i ∈ (R (clock (D.family hc) z.1)).fibre z.2 := by
  have he := frame_fixed _ R hR (covariant_fixed _ R hR hf (unframe_weak D hc hv hw hh))
  filter_upwards [he,frame_unframe_ae (D.family hc) w] with z hz h
  rw [← h]
  exact hz

theorem weighted_identification (hR : constant (D.family hc) R)
    (hf : fixed (D.family hc) R v) (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (hh : Weighted D v w) :
    ∀ᵐ t ∂time s, ∃ d : (R (clock (D.family hc) t)).Domain,
      ⇑((R (clock (D.family hc) t)).forward ((R (clock (D.family hc) t)).iota d)) =ᵐ[volume]
        (fun x => v (t,x)) ∧
      ∀ᵐ x ∂volume, ∀ i a,
        unframe (D.family hc) w (t,x) i a =
          ((D.family hc).leaf (clock (D.family hc) t)).coord
            (((D.family hc).leaf (clock (D.family hc) t)).gradient₁ _ (d.val a)) x i := by
  have hp : ∀ᵐ t ∂time s, ∀ᵐ x ∂volume, (R (clock (D.family hc) t)).P x (v (t,x)) = v (t,x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf] with t ht
    filter_upwards [ht] with x hx
    rw [hR]
    exact hx
  exact identification (D.family hc) R hv (unframe_mem _ hw) (unframe_weak D hc hv hw hh) hp

end Curvature.Optical.Massive.EnergySpace
