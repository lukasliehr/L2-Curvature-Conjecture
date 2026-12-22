import Curvature.Elliptic.ReferenceChart.Frame
import Curvature.Elliptic.ReferenceChart.Entries

/-!
# Reference chart conventions

Definition `st:fd038-2:conventions`. Spatial classes use coordinate
volume. The two chart sums and every ordered derivative array are
independent of representatives. The leaf measure is the one used
in the geometric scalar equation and in the initial data bounds.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Weighted (JetIndex StringIndex derivative)

theorem leafMeasure_eq (g : Field Mat) :
    leafMeasure g = volume.withDensity (fun x => ENNReal.ofReal (ρ g x)) := rfl

theorem leafMeasure_geometric (g : Field Mat) :
    leafMeasure g = Weighted.Geometric.measure ⊤ g := by
  rw [Weighted.Geometric.measure,Weighted.vol_top]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {j m : ℕ} {δ : ℝ} {f u : Field E}

theorem MemWeighted.congr (hf : MemWeighted m δ f) (he : f =ᵐ[volume] u) :
    MemWeighted m δ u ∧ weighted m δ f = weighted m δ u := by
  have he' : f =ᵐ[Weighted.vol ⊤] u := by rwa [Weighted.vol_top]
  refine ⟨memWeighted_iff.mpr ((memWeighted_iff.mp hf).congr he'),?_⟩
  rw [weighted_eq,weighted_eq]
  refine Finset.sum_congr rfl fun α _ => eLpNorm_congr_ae ?_
  have hd := hf.localSobolev.derivative_congr he' α
  rw [Weighted.vol_top] at hd
  exact hd.mono fun _ hx => congrArg (_ • ·) hx

theorem Mem.congr (hf : Mem m f) (he : f =ᵐ[volume] u) :
    Mem m u ∧ unweighted m f = unweighted m u := by
  have he' : f =ᵐ[Weighted.vol ⊤] u := by rwa [Weighted.vol_top]
  refine ⟨mem_iff.mpr ((mem_iff.mp hf).congr he'),?_⟩
  refine Finset.sum_congr rfl fun α _ => eLpNorm_congr_ae ?_
  simpa only [Weighted.vol_top] using hf.localSobolev.derivative_congr he' α

theorem Partials.ordered_congr (hf : Partials m f) (hu : Partials m u)
    (he : f =ᵐ[volume] u) (hj : j ≤ m) : D j f =ᵐ[volume] D j u := by
  have h (σ : StringIndex j) :
      (fun x => D j f x σ) =ᵐ[volume] fun x => D j u x σ := by
    simpa using (hf.ordered hj σ).eq_of_source (hu.ordered hj σ) (ae_restrict_of_ae he)
  filter_upwards [ae_all_iff.mpr h] with x hx using PiLp.ext hx

end Curvature.Elliptic.ReferenceChart
