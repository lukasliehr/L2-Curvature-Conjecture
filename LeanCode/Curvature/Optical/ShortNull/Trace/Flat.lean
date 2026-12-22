import Curvature.Fourier.GraphTrace
import Curvature.Fourier.Normalization.Gradient
import Curvature.Optical.ShortNull.Half.Flat
import Curvature.Sharp.ClassicalWeak

/-!
# The trace on a coordinate plane

For `st:short-null:trace`. A classical function with square integrable value and gradient has a
class of order one, whose squared norm is the sum of both squares. The graph trace over a
constant function is the restriction to a plane, with a value in the space of order one half.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology NNReal
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)
open Sobolev (Domain Hs L2Class axis classicalGradient HasWeakGradient)
open Fourier.HyperplaneTrace (complexModel)
open Fourier.GraphTrace (fourCost)

attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false

variable {G : Domain 3 → ℂ}

/-- The order-one class of a classical function. -/
theorem exists_one (hG : ContDiff ℝ 1 G) (h₀ : MemLp G 2 volume)
    (h₁ : MemLp (classicalGradient G) 2 volume) :
    ∃ u : Hs 1 3 ℂ, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] G ∧
      ‖u‖^2 = ‖h₀.toLp G‖^2 + ‖h₁.toLp (classicalGradient G)‖^2 := by
  have hw : HasWeakGradient ⊤ (h₀.toLp G) (h₁.toLp (classicalGradient G)) := by
    refine ⟨((Lp.memLp (h₀.toLp G)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      fun j => ?_⟩
    refine (Sharp.classical_weak (Ω := ⊤) hG.contDiffOn j).congr
      (ae_restrict_of_ae h₀.coeFn_toLp.symm) (ae_restrict_of_ae ?_)
    filter_upwards [h₁.coeFn_toLp] with x hx
    rw [hx]
    rfl
  obtain ⟨g,hg,_⟩ := Sobolev.weak_gradient_components hw
  obtain ⟨u,hu⟩ := (Fourier.Normalization.radial_iff_one (h₀.toLp G)).mp
    ((Fourier.Normalization.radial_iff_partials _).mpr fun j => ⟨g j,hg j⟩)
  refine ⟨u,hu ▸ h₀.coeFn_toLp,?_⟩
  rw [← hu] at hw
  rw [Hs.norm_one_sq hw,hu]

private theorem exists_bound (hG : ContDiff ℝ 1 G) (h₀ : MemLp G 2 volume)
    (h₁ : MemLp (classicalGradient G) 2 volume) :
    ∃ u : Hs 1 3 ℂ, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] G ∧
      ‖u‖ₑ ≤ eLpNorm G 2 volume + eLpNorm (classicalGradient G) 2 volume := by
  obtain ⟨u,hu,h⟩ := exists_one hG h₀ h₁
  refine ⟨u,hu,?_⟩
  have hs : ‖u‖ ≤ ‖h₀.toLp G‖ + ‖h₁.toLp (classicalGradient G)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [h,add_sq]
    have := mul_nonneg (norm_nonneg (h₀.toLp G)) (norm_nonneg (h₁.toLp (classicalGradient G)))
    linarith
  rw [← Lp.enorm_toLp h₀,← Lp.enorm_toLp h₁,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hs

/-- The three bounds for the restriction to the plane `{v} × ℝ²`. -/
theorem flat_trace (hG : ContDiff ℝ 1 G) (h₀ : MemLp G 2 volume)
    (h₁ : MemLp (classicalGradient G) 2 volume) (v : ℝ) :
    flatHalf (fun y : X => G (prependTime 2 (v,y))) ≤ ENNReal.ofReal (2^(-(1/2:ℝ))) *
        (eLpNorm G 2 volume + eLpNorm (classicalGradient G) 2 volume) ∧
      eLpNorm (fun y : X => G (prependTime 2 (v,y))) 2 volume ≤
        flatHalf (fun y : X => G (prependTime 2 (v,y))) ∧
      eLpNorm (fun y : X => G (prependTime 2 (v,y))) 4 volume ≤ ENNReal.ofReal fourCost *
        (eLpNorm G 2 volume + eLpNorm (classicalGradient G) 2 volume) := by
  obtain ⟨u,hu,hn⟩ := exists_bound hG h₀ h₁
  have hs : ContDiff ℝ ∞ (fun _ : Domain 2 => v) := contDiff_const
  have hl : LipschitzWith 0 (fun _ : Domain 2 => v) := LipschitzWith.const v
  let w := Fourier.GraphTrace.complexHalf (E := ℂ) hs u
  have hp : Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) w =
      Fourier.GraphTrace.trace (complexModel (1+2) ℂ) hs.continuous.measurable u :=
    DFunLike.congr_fun (Fourier.GraphTrace.complex_flat (E := ℂ) hs hl) u
  have hv : ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) w) =ᵐ[volume]
      fun y : X => G (prependTime 2 (v,y)) := by
    rw [hp]
    exact Fourier.GraphTrace.continuous_value (complexModel (1+2) ℂ) hs.continuous.measurable
      hG.continuous hu
  have he : flatHalf (fun y : X => G (prependTime 2 (v,y))) = ‖w‖ₑ := by
    rw [← flatHalf_congr hv,flatHalf_physical]
  have hb : ‖w‖ ≤ 2^(-(1/2:ℝ)) * ‖u‖ := by
    have h := Fourier.GraphTrace.complex_half (E := ℂ) hs hl
    rw [NNReal.coe_zero,add_zero,mul_one] at h
    exact ContinuousLinearMap.le_of_opNorm_le _ h u
  refine ⟨?_,?_,?_⟩
  · rw [he,← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ofReal_norm]
    gcongr
  · rw [he,← eLpNorm_congr_ae hv,← Lp.enorm_def]
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le _ _)
  · rw [← eLpNorm_congr_ae hv,hp]
    refine (Fourier.GraphTrace.trace_four (complexModel (1+2) ℂ)
      hs.continuous.measurable u).trans ?_
    gcongr

end Curvature.Optical.ShortNull
