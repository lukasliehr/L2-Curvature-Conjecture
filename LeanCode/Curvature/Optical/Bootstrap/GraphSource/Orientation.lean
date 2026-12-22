import Curvature.Optical.Bootstrap.GraphSource.Interior
import Curvature.Geometry.OrientedVolume.Atlas

/-!
# Restricting the spacetime orientation to interior times

For `st:fd113-1:graph-source` the time coordinate of the open product
chart is the identity. Restrict the given orientation to this chart
and compare the full left dual before taking its scalar contraction.
The lifted parallel frame gives the star on covectors as (y,−x).
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas OrientedVolume

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def interiorOrientation (o : d.Oriented) : d.interior.Oriented where
  basis := o.basis
  fibre r := o.fibre (includeInterior r)
  local_positive p hp := by
    obtain ⟨χ,hχ,he⟩ := o.local_positive _ (d.interior_mem hp)
    refine ⟨χ,hχ,?_⟩
    have hc : Continuous (includeInterior (a := a) (c := c) (M := M)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have ht : Tendsto includeInterior (𝓝[includeInterior ⁻¹' d.Ω] p)
        (𝓝[d.domain] (includeInterior p)) :=
      (hc.continuousWithinAt).tendsto_nhdsWithin (fun _ hw => d.interior_mem hw)
    filter_upwards [ht.eventually he] with r hr
    obtain ⟨hx,hh⟩ := hr
    have hm : r ∈ (box p.1 χ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
    refine ⟨hm,?_⟩
    rw [box_basis o.basis p.1 hχ hm]
    exact hh

theorem interior_flat (hq : includeInterior q ∈ d.Ω) :
    d.flat (includeInterior q) (d.interior_mem hq) = d.ambient.smooth.flat q := by
  apply LinearEquiv.ext
  intro u
  apply LinearMap.ext
  intro v
  exact d.metric_interior q u v

theorem interior_screen (hq : includeInterior q ∈ d.Ω) :
    d.screen (includeInterior q) (d.interior_mem hq) = d.interior.screen.fibre q := by
  unfold screen
  rw [interior_flat d hq,d.T_interior,d.V_interior hq]
  rfl

theorem interior_cutCurvature (q : times a c × M) :
    d.cutCurvature (includeInterior q) = d.ambient.smooth.curvatureTensor q := by
  letI := tangent_finite S (includeInterior q).2
  apply Optical.ext
  intro X
  rw [cutCurvature,value_pull,value,← Tensor.covariant_apply,tensorIn,
    LinearEquiv.apply_symm_apply,value]
  refine Eq.trans ?_ (d.ambient.smooth.curvatureTensor_apply (p := q) Fin.elim0 X).symm
  exact d.curvature_box (q := q) (chart_mem_maximalAtlas (I := S) (n := ∞) q.2)
    (mem_chart_source E q.2) (X 0) (X 1) (X 2) (X 3)

theorem interior_leftDual (o : d.Oriented) (hq : includeInterior q ∈ d.Ω) :
    letI := tangent_finite S (includeInterior q).2
    letI := tangent_finite A q
    Bel.leftDual (d.screen (includeInterior q) (d.interior_mem hq)).flat
      (o.fibre (includeInterior q)) (d.cutCurvature (includeInterior q)) =
    Bel.leftDual (d.ambient.smooth.flat q) ((d.interiorOrientation o).fibre q)
      (d.ambient.smooth.curvatureTensor q) := by
  letI := tangent_finite S (includeInterior q).2
  letI := tangent_finite A q
  rw [d.interior_screen hq,d.interior_cutCurvature]
  rfl

theorem interior_sigma (o : d.Oriented) (hq : includeInterior q ∈ d.Ω) :
    letI := tangent_finite S (includeInterior q).2
    let P := d.screen (includeInterior q) (d.interior_mem hq)
    Contraction.scalar P (Bel.leftDual P.flat (o.fibre (includeInterior q))
      (d.cutCurvature (includeInterior q))) =
        d.interior.sigmaField (d.interiorOrientation o) q := by
  letI := tangent_finite S (includeInterior q).2
  dsimp only
  rw [d.interior_leftDual o hq,d.interior_screen hq]
  rfl

theorem interior_volume (o : d.Oriented) (hq : includeInterior q ∈ d.Ω)
    (u v : TangentSpace S q.2) :
    d.volume o (includeInterior q) (d.interior_mem hq)
      ![d.T (includeInterior q),d.V (includeInterior q),(0,u),(0,v)] =
    d.interior.volume (d.interiorOrientation o) q ![d.ambient.T q,d.interior.V q,(0,u),(0,v)] := by
  rw [volume,d.interior_flat hq,d.T_interior,d.V_interior hq]
  rfl

end Curvature.Optical.ClosedData

namespace Curvature.Optical.Hodge.Setting

open ClosedData NormalFoliation
open Sharp (X)
open Tensor (oneFormEquiv)
open Bootstrap.GraphSource (orientation flipIndex)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Setting s E M) {z : ℝ × X} (ht : z.1 ∈ Ioo 0 s)

local notation "A₀" => 𝓘(ℝ,ℝ × E)
local notation "q" => G.point z ht
local notation "o" => G.d.interiorOrientation G.o
local notation "l" => G.openLift z ht
local notation "e" => G.e (Prod.fst z) (Prod.snd z)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem sigma_interior :
    G.d.interior.sigmaField o q = CutTrace.sigma G z := by
  rw [CutTrace.sigma,dif_pos (Geometry.inside ht)]
  exact (G.d.interior_sigma G.o (G.point_domain ht)).symm

theorem volume_interior :
    G.d.interior.volume o q ![G.d.ambient.T q,G.d.interior.V q,(l (e 0)).val,(l (e 1)).val] = 1 :=
  (G.d.interior_volume G.o (G.point_domain ht) (G.Z z (e 0)) (G.Z z (e 1))).symm.trans
    (G.oriented z (Geometry.inside ht))

theorem area_interior (i j : Fin 2) :
    letI := tangent_finite A₀ q
    Contraction.area (G.d.interior.screen.fibre q) ((o).fibre q) (l (e i)) (l (e j)) =
      Bel.Null.J i j := by
  letI := tangent_finite A₀ q
  have hd : finrank ℝ (TangentSpace A₀ q) = 4 :=
    (tangent_finrank (I := A₀) q).trans G.d.interior.dimension_four
  obtain ⟨b,hb,hT,hN,hx⟩ := Contraction.adapted
    (G.d.interior.screen.validAt (G.point_domain ht))
    (G.openLift_ortho ht (G.ortho (Geometry.inside ht))) hd
  have ho : b.orientation = (o).fibre q := ScreenAlgebra.orientation hb (by
    rw [hT,hN,hx,hx,Basis.map_apply,Basis.map_apply]
    exact G.volume_interior ht)
  have he := ScreenAlgebra.epsilon_eq hb ho i j
  rw [ScreenAlgebra.epsilon,hT,hN,hx,hx,Basis.map_apply,Basis.map_apply] at he
  rw [Contraction.area_apply]
  exact he

private theorem signed_entry (u : Fin 2 → ℝ) (i : Fin 2) :
    ∑ j, Bel.Null.J i j * u j = orientation i * u (flipIndex i) := by
  fin_cases i <;> simp [Fin.sum_univ_two,Bel.Null.J,orientation,flipIndex]

theorem star_interior (F : Tensor.Field (ℝ × E) (times 0 s × M) 0 1) (i : Fin 2) :
    oneFormEquiv _ (G.d.interior.star o F q) (l (e i)).val =
      orientation i * oneFormEquiv _ (F q) (l (e (flipIndex i))).val := by
  letI := tangent_finite A₀ q
  have he := G.openLift_ortho ht (G.ortho (Geometry.inside ht))
  have hs := G.d.interior.star_sum o (G.point_domain ht) he F (l (e i))
  simp only [Basis.map_apply,G.area_interior ht] at hs
  exact hs.trans (signed_entry (fun j => oneFormEquiv _ (F q) (l (e j)).val) i)

end Curvature.Optical.Hodge.Setting
