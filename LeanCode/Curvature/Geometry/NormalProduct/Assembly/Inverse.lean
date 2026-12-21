import Curvature.Geometry.NormalProduct.Assembly.Projection
import Curvature.Geometry.NormalProduct.Assembly.Transport
import Curvature.Geometry.NormalLapse.Inverse
import Curvature.Geometry.Time.Charts

/-!
# Smooth inverse of the normal product through both caps

The inverse clock component is the given smooth real clock. The
spatial component is evaluation on the initial leaf followed by the
inverse initial label map. These same representatives give full rank
of the forward derivative by the identity on the permitted side.

See `st:main:normal-product`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {a p : M}

local notation "S" => 𝓘(ℝ,X)

/-- Open representatives for every chart of the inverse label product. -/
def SmoothInverse (I : ModelWithCorners ℝ E H) (t : M → ℝ) (Y : M → N) : Prop :=
  ∀ χ ∈ maximalAtlas S ∞ N, ∀ p : M, Y p ∈ χ.source → ∀ a,
    p ∈ (extChartAt I a).source → ∃ (F : E → Model) (U : Set E),
      IsOpen U ∧ extChartAt I a p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        ∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ U →
          Y q ∈ χ.source ∧ F (extChartAt I a q) = (t q,χ (Y q))

/-- The same extension after converting the first component to an
inward endpoint coordinate or a middle-interval coordinate. -/
theorem SmoothInverse.time_chart {Y : M → N} (h : SmoothInverse I t Y) (A : Time.Chart J)
    {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S ∞ N)
    (hp : Y p ∈ χ.source) (ha : p ∈ (extChartAt I a).source) :
    ∃ (F : E → Model) (U : Set E), IsOpen U ∧ extChartAt I a p ∈ U ∧
      ContDiffOn ℝ ∞ F U ∧ ∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ U →
        Y q ∈ χ.source ∧ F (extChartAt I a q) = (A.forward (t q),χ (Y q)) := by
  obtain ⟨G,U,ho,hm,hg,he⟩ := h χ hχ p hp a ha
  refine ⟨fun x => (A.forward (G x).1,(G x).2),U,ho,hm,
    (A.forward_smooth.comp_contDiffOn hg.fst).prodMk hg.snd,?_⟩
  intro q hq hu
  exact ⟨(he q hq hu).1,by simp only [(he q hq hu).2]⟩

namespace Space

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)
    {s : J} (d : N ≃ₘ^∞⟮S,S⟯ Leaf J t s)

theorem inverse_smooth : SmoothInverse I t (h.returnLabel ht hall d) := by
  intro χ hχ p hp a ha
  let O := d.symm ⁻¹' χ.source
  have ho : IsOpen O := χ.open_source.preimage d.symm.continuous
  have hc : ContMDiffOn S S ∞ (χ ∘ d.symm) O :=
    (contMDiffOn_of_mem_maximalAtlas hχ).comp d.symm.contMDiff.contMDiffOn (mapsTo_preimage _ _)
  obtain ⟨F,U,hU,hm,hF,he⟩ := h.leaf_readout (Y := h.evaluate ht hall s)
    (h.trajectory_extensions ht hall s.property) ho hc ha hp
  obtain ⟨τ,V,B⟩ := ht p a ha
  refine ⟨fun x => (τ x,F x),V ∩ U,B.isOpen.inter hU,⟨B.mem,hm⟩,
    (B.smooth.mono inter_subset_left).prodMk (hF.mono inter_subset_right),?_⟩
  intro q hq hu
  obtain ⟨hx,hy⟩ := he q hq hu.2
  exact ⟨hx,Prod.ext (B.agrees _ hq hu.1) hy⟩

variable [IsManifold S ∞ N]

theorem labelled_chart {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S ∞ N)
    {r : ℝ} (hr : r ∈ J.carrier) {x : N} (hx : x ∈ χ.source)
    (ha : h.labelled ht hall d (r,x) ∈ (extChartAt I a).source) :
    ∃ R : NormalLapse.Rep I J (h.labelled ht hall d) χ a, (r,χ x) ∈ R.D := by
  have hd : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [finrank_prod,finrank_self,h.slab.spatial,h.slab.dimension]
  have hι : ContMDiff S I ∞ (fun x => (d x).val) := (h.slab.smooth s).comp d.contMDiff
  obtain ⟨R,hR⟩ := h.trajectory_product ht hall hι hχ hr hx ha
  have h₀ : h.returnLabel ht hall d (h.labelled ht hall d (r,x)) ∈ χ.source := by
    rwa [h.return_labelled ht hall d hr]
  obtain ⟨G,U,ho,hm,hG,he⟩ := h.inverse_smooth ht hall d χ hχ _ h₀ a ha
  have hi (v : ℝ) (hv : v ∈ J.carrier) (y : N) (_ : y ∈ χ.source)
      (hp : h.labelled ht hall d (v,y) ∈ (extChartAt I a).source)
      (hu : extChartAt I a (h.labelled ht hall d (v,y)) ∈ U) :
      G (extChartAt I a (h.labelled ht hall d (v,y))) = (v,χ y) := by
    rw [(he _ hp hu).2,h.return_labelled ht hall d hv]
    exact Prod.ext (h.trajectory_level ht hall (d y).val hv) rfl
  obtain ⟨Q,hQ,_⟩ := NormalLapse.Rep.of_inverse hd R.isOpen ho R.smooth (hG.of_le (by simp))
    R.maps R.agrees hi hr hx hR hm
  exact ⟨Q,hQ⟩

end Space
end Curvature.Temporal
