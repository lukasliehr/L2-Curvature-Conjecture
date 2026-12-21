import Curvature.Initial.Bounds.Graphs

/-!
# Area on the graph of a global phase

Definition 66.4, `st:fd089-2:graphs`. Identify the measure in the
regular level definition with the pushforward of the horizontal
chart measure. The result uses the actual chart in the graph datum.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Bounds
open Inversion (X Seed)
open Angular (Sphere)
open Parabolic.Graph (Field Label Plane)
open Atlas

local notation "I" => 𝓘(ℝ,X)
local notation "P" => 𝓘(ℝ,Plane)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {w : Sphere}
namespace Coordinates
variable (c : Coordinates u w) (L : X ≃L[ℝ] Label) (s : ℝ)

def adapted : Coarea.AdaptedChart univ (fun x => u (x,w)) L where
  chart := (c.chart.symm.toHomeomorph.trans L.symm.toHomeomorph).toOpenPartialHomeomorph
  smooth := (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨(L.symm.contDiff.contMDiff.comp c.chart.symm.contMDiff).contMDiffOn,
      (c.chart.contMDiff.comp L.contDiff.contMDiff).contMDiffOn⟩
  subset := Subset.rfl
  coordinates := by
    intro x _
    change (L (L.symm (c.chart.symm x))).1 = _
    rw [ContinuousLinearEquiv.apply_symm_apply,c.inverse_level]

def leafChart :
    OpenPartialHomeomorph (LocalLevels.level univ (fun x => u (x,w)) s) Plane :=
  ((c.adapted L).slice s).coordinates ⟨c.chart (s,0),trivial,c.level (s,0)⟩

theorem leaf_inverse (y : Plane) :
    ((c.leafChart L s).symm y).val = c.chart (s,y) := by
  let B := (c.adapted L).slice s
  let p : LocalLevels.level univ (fun x => u (x,w)) s := ⟨c.chart (s,0),trivial,c.level (s,0)⟩
  change (B.inverseParam p y).val = _
  rw [B.inverseParam_apply p (show y ∈ B.target from trivial)]
  change c.chart (L (L.symm (s,y))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Coordinates

namespace GraphData

variable (d : GraphData g u) (w : Sphere) (s : ℝ)

abbrev level := LocalLevels.level univ (fun x => u (x,w)) s
abbrev leafChart := (d.coords w).leafChart (d.levels w).split s

theorem leaf_atlas :
    letI := ((d.levels w).embedded s).charted
    d.leafChart w s ∈ maximalAtlas P ∞ (level (u := u) w s) :=
  ((d.coords w).adapted (d.levels w).split).slice_atlas ((d.levels w).embedded s) _

theorem leaf_vectors (x : level (u := u) w s) (v : Plane) :
    letI := ((d.levels w).embedded s).charted
    (d.levels w).incl s x ((differential (d.leaf_atlas w s)
      (show x ∈ (d.leafChart w s).source from trivial)).symm v) =
      fderiv ℝ (fun y => (d.coords w).chart (s,y)) (d.leafChart w s x) v := by
  letI := ((d.levels w).embedded s).charted
  letI := ((d.levels w).embedded s).manifold
  have ha : OpenPartialHomeomorph.refl X ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas x.val
  have hd := coordinate_deriv (d.leaf_atlas w s) (show x ∈ (d.leafChart w s).source from trivial)
    ha (f := Subtype.val) (by trivial)
    (((d.levels w).embedded s).inclusion_smooth.mdifferentiable (by simp) x) v
  have he : (OpenPartialHomeomorph.refl X) ∘
      (Subtype.val : level (u := u) w s → X) ∘ (d.leafChart w s).symm =
      fun y => (d.coords w).chart (s,y) := funext ((d.coords w).leaf_inverse _ s)
  rw [he] at hd
  have hh (a : TangentSpace I x.val) : differential ha (show x.val ∈
      (OpenPartialHomeomorph.refl X).source from trivial) a = (a : X) := by
    change mfderiv I I (id : X → X) x.val a = _
    rw [mfderiv_id]
    rfl
  rw [hh] at hd
  exact hd.symm

theorem coefficients_eq :
    letI := ((d.levels w).embedded s).charted
    coefficients (d.leafChart w s) ((d.levels w).gamma s) =
      fun y => RicciCoordinates.form ((d.coords w).gamma g s y) := by
  letI := ((d.levels w).embedded s).charted
  letI := ((d.levels w).embedded s).manifold
  funext y
  obtain ⟨x,hx,rfl⟩ := (d.leafChart w s).surjOn (show y ∈ (d.leafChart w s).target from trivial)
  have he : (d.coords w).chart (s,d.leafChart w s x) = x.val :=
    ((d.coords w).leaf_inverse _ s _).symm.trans (congrArg Subtype.val ((d.leafChart w s).left_inv hx))
  ext v z
  rw [coefficients_apply (d.leaf_atlas w s) hx,LocalLevels.Data.gamma,
    (d.levels w).restrict_apply,d.leaf_vectors,d.leaf_vectors,(d.coords w).pullback,he]
  rfl

theorem chart_area :
    (d.area w s).map (d.leafChart w s) =
    EntireGraph.chartArea (d.coords w).Q g ((d.coords w).slice s) := by
  letI := ((d.levels w).embedded s).charted
  letI := ((d.levels w).embedded s).manifold
  have he := Coarea.map_chart_volume basis ((d.levels w).riemannian s) (d.leaf_atlas w s)
  change ((d.area w s).restrict univ).map (d.leafChart w s) =
    (volume.restrict (univ : Set Plane)).withDensity _ at he
  rw [Measure.restrict_univ,Measure.restrict_univ] at he
  rw [he,EntireGraph.chartArea]
  apply congrArg (Measure.withDensity volume)
  funext y
  rw [Coarea.density_formula basis ((d.levels w).riemannian s) (d.leaf_atlas w s)
    (show y ∈ (d.leafChart w s).target from trivial),d.coefficients_eq]
  exact congrArg (fun A : RicciCoordinates.Mat 2 => ENNReal.ofReal (Real.sqrt A.det))
    (RicciCoordinates.gram_form ((d.coords w).gamma g s y))

theorem area_eq : (d.area w s).map Subtype.val =
    EntireGraph.area (d.coords w).Q g ((d.coords w).slice s) := by
  let χ := d.leafChart w s
  have hm : Measurable χ := (continuousOn_univ.mp χ.continuousOn).measurable
  have hF := (EntireGraph.smooth ((d.coords w).slice_smooth s) (d.coords w).Q).continuous.measurable
  rw [EntireGraph.area,← d.chart_area,Measure.map_map hF hm]
  apply congrArg (fun f => Measure.map f (d.area w s))
  funext x
  exact (congrArg Subtype.val (χ.left_inv (show x ∈ χ.source from trivial))).symm.trans
    (((d.coords w).leaf_inverse _ s _).trans ((d.coords w).graph s _))

end GraphData
end Curvature.Initial.Bounds
