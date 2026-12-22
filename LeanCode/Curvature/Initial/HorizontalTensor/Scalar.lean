import Curvature.Initial.HorizontalTensor.Length
import Curvature.Initial.HorizontalCalculus.Embeddings.Component
import Curvature.Initial.PlanarMultipliers.Energy

/-!
# The scalar first-order norm on a leaf

Use the L² realizations of the classical components even for
noncompact fields. Both implications use the unique weak gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open Sobolev (Gradient HasWeakGradient)
open PlanarMultipliers (physical represents)
open HorizontalCalculus (smooth_pull)

theorem classical_weak {f : Plane → ℂ} (hf : ContDiff ℝ 1 f) :
    HasWeakGradient ⊤ f (classicalGradient f) :=
  ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,fun j =>
    Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn (axis j)⟩

theorem scalar_first {f : Plane → ℂ} (hs : ContDiff ℝ 1 f)
    (hf : eLpNorm f 2 volume < ⊤) (hd : eLpNorm (classicalGradient f) 2 volume < ⊤) :
    size 1 f ≤ eLpNorm f 2 volume + eLpNorm (classicalGradient f) 2 volume := by
  have a : MemLp f 2 volume := ⟨hs.continuous.aestronglyMeasurable,hf⟩
  have b : MemLp (classicalGradient f) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous hs).aestronglyMeasurable,hd⟩
  have he : HasWeakGradient ⊤ (a.toLp f) (b.toLp _) := by
    refine ⟨((Lp.memLp (a.toLp f)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j => ?_⟩
    refine ((classical_weak hs).2 j).congr (ae_restrict_of_ae a.coeFn_toLp.symm)
      (ae_restrict_of_ae ?_)
    filter_upwards [b.coeFn_toLp] with x hx
    exact congrArg (fun z : Gradient 2 ℂ => z j) hx.symm
  obtain ⟨v,hv,_⟩ := Sobolev.weak_gradient_components he
  obtain ⟨u,hu⟩ := (Fourier.Normalization.radial_iff_one (a.toLp f)).mp
    ((Fourier.Normalization.radial_iff_partials _).mpr fun j => ⟨v j,hv j⟩)
  have hw : HasWeakGradient ⊤ (Hs.physical zero_le_one u) (b.toLp _) := by rw [hu]; exact he
  have hr : Represents f u := represents zero_le_one (by rw [hu]; exact a.coeFn_toLp)
  have hh : ‖u‖ ≤ ‖a.toLp f‖ + ‖b.toLp _‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Hs.norm_one_sq hw,hu]
    nlinarith [mul_nonneg (norm_nonneg (a.toLp f)) (norm_nonneg (b.toLp _))]
  rw [hr.size_eq,← Lp.enorm_toLp a,← Lp.enorm_toLp b,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hh

theorem scalar_derivative {f : Plane → ℂ} (hs : ContDiff ℝ 1 f) (hf : size 1 f < ⊤) :
    eLpNorm (classicalGradient f) 2 volume ≤ size 1 f := by
  obtain ⟨u,hu⟩ := Norms.finite_iff.mp hf.ne
  obtain ⟨v,hv⟩ := Hs.exists_gradient u
  have hw : HasWeakGradient ⊤ f v :=
    ⟨(classical_weak hs).1,fun j => (hv.2 j).congr
      (ae_restrict_of_ae (physical zero_le_one hu)) EventuallyEq.rfl⟩
  have he : classicalGradient f =ᵐ[volume] v := by
    simpa using (classical_weak hs).unique hw
  rw [eLpNorm_congr_ae he,← Lp.enorm_def,hu.size_eq,enorm_le_iff_norm_le]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Hs.norm_one_sq hv]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem smooth_measurable {u : ComplexField r t} (hs : s ∈ times 2) (hu : SmoothRow F w s u) :
    MeasurableRow F w s u :=
  fun i => ((hu i).pull_continuous hs).aestronglyMeasurable

end Curvature.Initial.HorizontalTensor
