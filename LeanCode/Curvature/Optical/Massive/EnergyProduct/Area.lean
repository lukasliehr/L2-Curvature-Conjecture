import Curvature.Optical.Massive.EnergySpace.Identification
import Curvature.Optical.Massive.EnergyProduct.Bulk

/-!
# The order-one area norm in a constrained list

On good slices the area graph contains the specified field, including
the projection condition. Both comparisons use the same domain and
the true graph norm. The integral is taken over restricted time.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.EnergyProduct

open Sharp (X Cutoff slab time)
open Sharp.Euclidean (realSize)
open EnergySpace (Spatial clock clock_eq)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s C₀ h η : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    (F : Family C₀ h η s) (R : F.Bundle p q) {g : Base → Ambient p q}
    {U : ℝ → First (Ambient p q)}

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 850000


def Fixed (g : Base → Ambient p q) :=
  ∀ᵐ t ∂time s, ∀ᵐ x ∂volume, (R (clock F t)).P x (g (t,x)) = g (t,x)

def areaSize (g : Base → Ambient p q) (t : ℝ) :=
  let D := R (clock F t)
  D.size 1 (D.back (slice volume g t))

def spatialNorm (g : Base → Ambient p q) := eLpNorm (areaSize F R g) 2 (time s)

theorem area_value {K : ℝ} {L : Sharp.Frame.Leaf K} (D : Projection L p q)
    (u : First (Ambient p q)) (v : L2Class 2 (Ambient p q))
    (hv : Hs.realPhysical zero_le_one u = v)
    (hf : ∀ᵐ x ∂volume, D.P x (v x) = v x) :
    ∃ d : D.Domain, D.forward (D.iota d) = v ∧ D.size 1 (D.back v) = ‖d‖ₑ := by
  obtain ⟨d,hd,_⟩ := D.back_one u
  rw [hv] at hd
  refine ⟨d,?_,?_⟩
  · rw [hd]
    exact Lp.ext ((D.forward_back v).trans hf)
  · exact (congrArg (D.size 1) hd.symm).trans (D.size_one d)

private theorem compare_leaf {K : ℝ} {L : Sharp.Frame.Leaf K} (D : Projection L p q)
    (u : First (Ambient p q)) (v : L2Class 2 (Ambient p q)) (f : X → Ambient p q)
    (he : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f)
    (hv : ⇑v =ᵐ[volume] f) (hf : ∀ᵐ x ∂volume, D.P x (f x) = f x) :
    ‖u‖ₑ ≤ ENNReal.ofReal (bound K p q 1) * ‖D.size 1 (D.back v)‖ₑ ∧
      ‖D.size 1 (D.back v)‖ₑ ≤ ENNReal.ofReal (bound K p q 1) * ‖u‖ₑ := by
  have hw : Hs.realPhysical zero_le_one u = v := Lp.ext (he.trans hv.symm)
  have heq : D.forward (D.back v) = v := by
    refine Lp.ext ((D.forward_back v).trans ?_)
    filter_upwards [hv,hf] with x hx h'
    change D.P x (v x) = v x
    rw [hx,h']
  have hs : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h₁ := D.forward_size hs (D.back v)
  rw [heq] at h₁
  rw [enorm_eq_self,← Sharp.Euclidean.realSize_physical zero_le_one u,hw]
  exact ⟨h₁,D.back_size hs v⟩

theorem area_comparison (hU : EnergySpace.Spatial s g U) (hf : Fixed F R g) :
    eLpNorm U 2 (time s) ≤ ENNReal.ofReal (bound (4*C₀) p q 1) * spatialNorm F R g ∧
    spatialNorm F R g ≤ ENNReal.ofReal (bound (4*C₀) p q 1) * eLpNorm U 2 (time s) := by
  have he : ∀ᵐ t ∂time s, ‖U t‖ₑ ≤ ENNReal.ofReal (bound (4*C₀) p q 1) * ‖areaSize F R g t‖ₑ ∧
      ‖areaSize F R g t‖ₑ ≤ ENNReal.ofReal (bound (4*C₀) p q 1) * ‖U t‖ₑ := by
    filter_upwards [hU.ae,hf] with t ht ht'
    exact compare_leaf (R (clock F t)) (U t) (slice volume g t) (fun x => g (t,x))
      ht (Fourier.ProductL2.coe_slice ((Lp.memLp _).ae_eq ht)) ht'
  exact ⟨eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := Real.toNNReal (bound (4*C₀) p q 1))
    (he.mono fun _ h => h.1) _,eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
    (c := Real.toNNReal (bound (4*C₀) p q 1)) (he.mono fun _ h => h.2) _⟩

theorem spatial_finite (hU : EnergySpace.Spatial s g U) (hf : Fixed F R g) : spatialNorm F R g < ⊤ :=
  (area_comparison F R hU hf).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.mem.2)

end Curvature.Optical.Massive.EnergyProduct
