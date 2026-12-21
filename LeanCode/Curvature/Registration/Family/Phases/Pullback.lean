import Curvature.Registration.Family.Geometry.Coordinates

/-!
# Smooth fields in the global normal chart

The inverse frame is the differential of the spatial label readout
together with the clock derivative. We compose their open representatives
with the actual normal product, so the resulting coordinate vectors
are smooth on the closed slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab

open Harmonic (X)
open Temporal (Model)
open Bel (ChartSmooth)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable (R : UnitSlab true)

/-- Compose a vector-valued chart germ with the terminal product. -/
theorem readout_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R.M → F} (h : ∀ p : R.M, ∃ (g : E₄ → F) (U : Set E₄),
      IsOpen U ∧ extChartAt A p p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
        ∀ q ∈ (extChartAt A p).source, extChartAt A p q ∈ U → g (extChartAt A p q) = f q) :
    ChartSmooth SpatialCap.slab (f ∘ R.Y) := by
  rintro ⟨s,x⟩ hz
  let p := R.Y (s,x)
  obtain ⟨g,U,ho,hm,hg,he⟩ := h p
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas _
  obtain ⟨B,hB⟩ := R.product.chart χ hχ s hz.1 x (mem_chart_source _ _) p
    (mem_extChartAt_source _)
  have he' (t : ℝ) (ht : t ∈ R.J.carrier) (y : X) (hy : (t,y) ∈ B.D) :
      B.f (t,y) = extChartAt A p (R.Y (t,y)) := B.agrees t ht y (mem_univ _) hy
  refine ⟨g ∘ B.f,B.D ∩ B.f ⁻¹' U,B.smooth.continuousOn.isOpen_inter_preimage B.isOpen ho,
    ⟨hB,?_⟩,hg.comp (B.smooth.mono inter_subset_left) inter_subset_right,?_⟩
  · rw [mem_preimage,he' s hz.1 x hB]
    exact hm
  · rintro ⟨t,y⟩ hty
    rw [Function.comp_apply,he' t hty.1.1 y hty.2.1]
    exact he _ (B.maps _ hty.1.1 y (mem_univ _) hty.2.1)
      ((he' t hty.1.1 y hty.2.1) ▸ hty.2.2)

theorem pullback_smooth {V : ∀ p : R.M, TangentSpace A p} (hV : SmoothField A V) :
    ChartSmooth SpatialCap.slab (fun z => (R.frame z.1 z.2).inverse (V (R.Y z))) := by
  let f (p : R.M) := Einstein.spacetime.symm (mvfderiv A R.coordinates.toFun p (V p))
  have hs : ChartSmooth SpatialCap.slab (f ∘ R.Y) := by
    apply R.readout_smooth
    intro p
    have hp := mem_extChartAt_source (I := A) p
    obtain ⟨F,U,hF⟩ := R.forward_germ p p hp
    obtain ⟨Y,W,hY⟩ := hV p p hp
    refine ⟨fun x => Einstein.spacetime.symm (fderiv ℝ F x (Y x)),U ∩ W,
      hF.isOpen.inter hY.isOpen,⟨hF.mem,hY.mem⟩,
      Einstein.spacetime.symm.contDiff.comp_contDiffOn
        (((hF.smooth.fderiv_of_isOpen hF.isOpen (by simp)).mono inter_subset_left).clm_apply
          (hY.smooth.mono inter_subset_right)),fun q hq hu => ?_⟩
    dsimp only
    rw [hY.eval hq hu.2,hF.deriv hq hu.1 (R.coordinate_forward.mdifferentiable (by simp) _)]
    rw [chartD,extChartAt_model_space_eq_id]
    change Einstein.spacetime.symm (mfderiv 𝓘(ℝ,E₄) 𝓘(ℝ,E₄) id _ _) = _
    rw [mfderiv_id]
    rfl
  intro z hz
  obtain ⟨g,U,ho,hm,hg,he⟩ := hs z hz
  exact ⟨g,U,ho,hm,hg,fun x hx => (he hx).trans (R.frame_inverse_read hx.1 _).symm⟩

end Curvature.Registration.UnitSlab
