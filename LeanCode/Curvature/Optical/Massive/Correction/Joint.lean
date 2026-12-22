import Curvature.Optical.Massive.Correction.Bulk
import Curvature.Optical.Massive.EnergyProduct.Bulk

/-!
# Bulk representatives of the time derivatives and the mixed error

The two ways of specifying a section, by a Bochner path or by a
jointly measurable function on the slab, both give an actual joint
class with the stated almost everywhere values of its spatial slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open EnergyProduct (restrict)

variable {s : ℝ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]

theorem path_bulk {u : Time s → L2Class 2 W} (hu : MemLp u 2 (intervalMeasure s)) :
    ∃ U : Bulk s W, slice volume U =ᵐ[intervalMeasure s] u ∧
      ‖U‖ₑ = eLpNorm u 2 (intervalMeasure s) := by
  let U := (Besov.sections s W).symm (hu.toLp _)
  have he : Besov.sections s W U = hu.toLp _ := (Besov.sections s W).apply_symm_apply _
  refine ⟨U,?_,?_⟩
  · have hh := Besov.sections_ae U
    rw [he] at hh
    exact hh.symm.trans hu.coeFn_toLp
  rw [← ofReal_norm,← (Besov.sections s W).norm_map,he,ofReal_norm,Lp.enorm_def,
    eLpNorm_congr_ae hu.coeFn_toLp]

omit [CompleteSpace W] in
theorem field_bulk (χ : Cutoff) {v : ℝ × X → W} (hv : MemLp v 2 (slab s)) :
    ∃ V : Bulk s W, (∀ᵐ t : Time s ∂intervalMeasure s,
      ⇑(slice volume V t) =ᵐ[volume] fun x => v (t,x)) ∧
      Xq χ .two V = Xq χ .two (restrict s v) ∧ ‖V‖ₑ = eLpNorm v 2 (slab s) := by
  have hh : MemLp (restrict s v) 2 ((intervalMeasure s).prod volume) :=
    hv.comp_measurePreserving (Planar.Bands.restrict_measure s)
  let V := hh.toLp _
  have he : ⇑V =ᵐ[(intervalMeasure s).prod volume] restrict s v := hh.coeFn_toLp
  have ha := mem_admissible (Lp.memLp V)
  have hb : Admissible .two (restrict s v) (slice volume V) := by
    refine ⟨hh.1,fun _ => ?_,by simp⟩
    filter_upwards [ha.two rfl,Measure.ae_ae_eq_curry_of_prod he]
      with t ht ht' using ht.trans ht'
  refine ⟨V,hb.two rfl,(Xq_eq χ ha).trans (Xq_eq χ hb).symm,?_⟩
  rw [Lp.enorm_def,eLpNorm_congr_ae he]
  exact eLpNorm_comp_measurePreserving hv.1 (Planar.Bands.restrict_measure s)

end Curvature.Optical.Massive.Correction
