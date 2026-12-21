import Curvature.Sharp.Setting.Slices.Graph

/-!
# Measurable H¹-valued time sections

Use the graph and its continuous inverse on the one common set
of good slices. The integrated identity is in extended norms
until global square integrability has been proved.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice slice_mem coe_slice)
open Fourier.TimeSlices (window length WeakTime Represents)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Energy
variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : Energy T E)

attribute [local instance] complete sepE sep


local instance gradSep : SeparableSpace (Gradient 2 E) := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  infer_instance

theorem spatial_exists :
    ∃ z : ℝ → H 1 E, AEStronglyMeasurable z (time T) ∧
      (∀ᵐ t ∂time T, Hs.physical zero_le_one (z t) = u.value t) ∧
      (∀ᵐ t ∂time T, ‖z t‖^2 = ‖slice volume u.v t‖^2 + ‖slice volume u.dx t‖^2) := by
  let F : ℝ → SlabGraph.Pair E := fun t => (u.value t,slice volume u.dx t)
  have hv := (Fourier.ProductL2.mem_slice u.v_measurable u.v_mem).1
  have hd := (Fourier.ProductL2.mem_slice u.dx_measurable u.dx_mem).1
  have hm : AEStronglyMeasurable F (time T) := (hv.1.congr u.value_ae.symm).prodMk hd.1
  have hh : ∀ᵐ t ∂time T, F t ∈ SlabGraph.graph E := by
    filter_upwards [u.gradient,slice_mem u.dx_measurable u.dx_mem] with t ht hs
    exact SlabGraph.congr ht EventuallyEq.rfl (coe_slice hs).symm
  obtain ⟨G,hG,he⟩ := Subspace.measurable (SlabGraph.graph E) hm hh
  refine ⟨fun t => SlabGraph.inverse (G t),SlabGraph.inverse.continuous.comp_aestronglyMeasurable hG,
    ?_,?_⟩
  · filter_upwards [he] with t ht
    rw [SlabGraph.physical_inverse,ht]
  · filter_upwards [he,u.value_ae] with t ht hu
    change ‖SlabGraph.inverseLinear (G t)‖ ^ 2 = _
    rw [SlabGraph.inverse_norm,ht]
    simp only [F,hu]

def space : ℝ → H 1 E := u.spatial_exists.choose

theorem space_measurable : AEStronglyMeasurable u.space (time T) :=
  u.spatial_exists.choose_spec.1

theorem space_value : ∀ᵐ t ∂time T, Hs.physical zero_le_one (u.space t) = u.value t :=
  u.spatial_exists.choose_spec.2.1

theorem space_norm : ∀ᵐ t ∂time T,
    ‖u.space t‖^2 = ‖slice volume u.v t‖^2 + ‖slice volume u.dx t‖^2 :=
  u.spatial_exists.choose_spec.2.2

theorem space_sq :
    eLpNorm u.space 2 (time T) ^ 2 = eLpNorm u.v 2 (slab T) ^ 2 +
      eLpNorm u.dx 2 (slab T) ^ 2 := by
  obtain ⟨hv,he⟩ := Fourier.ProductL2.mem_slice u.v_measurable u.v_mem
  obtain ⟨_,he'⟩ := Fourier.ProductL2.mem_slice u.dx_measurable u.dx_mem
  rw [slab,← he,← he',Fourier.ProductL2.slice_square,Fourier.ProductL2.slice_square,
    Fourier.ProductL2.slice_square,← lintegral_add_left' (hv.1.enorm.pow_const (2:ℕ))]
  refine lintegral_congr_ae ?_
  filter_upwards [u.space_norm] with t ht
  simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),ht,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

theorem space_mem : MemLp u.space 2 (time T) := by
  refine ⟨u.space_measurable,?_⟩
  have hh : eLpNorm u.space 2 (time T) ^ 2 < ⊤ := by
    rw [u.space_sq]
    have := u.v_mem.2
    have := u.dx_mem.2
    finiteness
  exact (ENNReal.pow_lt_top_iff.mp hh).resolve_right (by decide)

end Energy
end Curvature.Sharp
