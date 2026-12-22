import Curvature.Optical.Planar.Euclidean.Assembly

/-!
# Real list primitives and isometric complexification

The heat inputs are real lists. Complexification preserves the full
time majorant on every spatial ray, the zero convention, the actual
L² slice classes and all Fourier block lengths.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean
open Sharp (X Cutoff slab time primitive majorant)
open Sobolev (L2Class Hs Complexified embedL2)
open Sobolev.Complexified (embed realPart)
open Fourier.ProductL2 (slice)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Cutoff) {ι : Type*} [Fintype ι]

theorem embed_primitive (T : ℝ) (F : ℝ × X → E) :
    primitive T (embed ∘ F) = embed ∘ primitive T F := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have he (x : X) : majorant T (embed ∘ F) x = majorant T F x :=
    lintegral_congr fun _ => embed.enorm_map _
  funext z
  rw [Function.comp_apply,primitive,primitive,he]
  split
  · exact embed.integral_comp_comm _
  · exact (map_zero embed).symm

theorem fourier_embed (q : ℝ≥0∞) (T : ℝ) (F : ℝ × X → E) :
    Bands.fourier C q T (embed ∘ F) = Bands.realFourier C q T F := by
  refine tsum_congr fun j => eLpNorm_congr_enorm_ae (.of_forall fun t => ?_)
  rw [Sharp.RealEnergy.slice_embed,← Sharp.embed_realProject,← ofReal_norm,
    Sobolev.norm_embedL2,ofReal_norm]

theorem recover (v : L2Class 2 E) :
    (realPart E).compLpL 2 volume (embedL2 v) = v := by
  apply Lp.ext
  filter_upwards [(realPart E).coeFn_compLpL (embedL2 v),Sobolev.embedL2_ae v] with x hx he
  rw [hx,he,Complexified.realPart_embed]

theorem real_output {F : ℝ × X → E} (h : Output T (embed ∘ F)) : Output T F := by
  have hm := h.mem
  have hc := h.continuous
  rw [embed_primitive] at hm hc
  refine ⟨?_,fun t ht => Complexified.memLp_embed_iff.mp (hm t ht),?_⟩
  · filter_upwards [h.rays] with x hx
    exact memLp_one_iff_integrable.mp (Complexified.memLp_embed_iff.mp
      (memLp_one_iff_integrable.mpr hx))
  · refine (((realPart E).compLpL 2 volume).continuous.comp_continuousOn hc).congr ?_
    intro t _
    rw [Function.comp_apply,Sharp.RealEnergy.slice_embed,recover]

variable {C}

theorem assemble_real {A : ℝ≥0∞} (hT : 0 < T) (v : ι → E)
    {f : ι → ℝ × X → ℂ} {F : ℝ × X → E} (hf : ∀ i, Scalar C T (f i) A)
    (he : ∀ z, embed (F z) = ∑ i, f i z • embed (v i)) :
    Output T F ∧ Bands.realFourier C ⊤ T (primitive T F) ≤ (∑ i, ‖v i‖ₑ) * A := by
  obtain ⟨ho,hb⟩ := assemble hT (embed ∘ v) (F := embed ∘ F) hf he
  rw [embed_primitive,fourier_embed] at hb
  exact ⟨real_output ho,by simpa only [Function.comp_apply,LinearIsometry.enorm_map] using hb⟩

end Curvature.Optical.Planar.Euclidean
