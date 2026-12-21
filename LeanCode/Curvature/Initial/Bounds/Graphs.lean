import Curvature.Initial.Bounds.Geometry
import Curvature.Initial.Bounds.Norms
import Curvature.Initial.EntireGraph
import Curvature.Initial.GlobalHeight

/-!
# Graph coordinates for a phase

Definition 66.4, `st:fd089-2:graphs`. Complete each horizontal
isometry by the prescribed vertical unit vector. The resulting
matrix Q may have either orientation. Store the height in the
isometric plane coordinates. No angular smoothness of these
coordinates and no affine exterior are required.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Bounds
open Inversion (X Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Label Plane pointMap)
open RicciCoordinates (Mat form)
open EntireGraph (base induced rho F)
open Sobolev (axis)

structure Coordinates (u : Seed) (w : Sphere) where
  Q : Mat 3
  orthogonal : Qᵀ * Q = 1
  vertical : euclideanOperator Q (axis 2) = w.val
  height : Label → ℝ
  smooth : ContDiff ℝ ∞ height
  chart : Label ≃ₘ^∞⟮𝓘(ℝ,Label),𝓘(ℝ,X)⟯ X
  graph : ∀ s y, chart (s,y) = F Q (fun z => height (s,z)) y
  level : ∀ z, u (chart z,w) = z.1
  slope : ∀ s y, ‖fderiv ℝ (fun z => height (s,z)) y‖ ≤ 1/2
  speed : ∀ s y, deriv (fun t => height (t,y)) s ∈ Icc (1/2) (3/2)

structure GraphData (g : Field) (u : Seed) extends Regular g u where
  comparable : ∀ x, EntireGraph.Comparable (g x)
  coords : ∀ w, Coordinates u w

variable {g : Field} {u : Seed} {w : Sphere}

namespace Coordinates
variable (c : Coordinates u w)

def slice (s : ℝ) (y : Plane) := c.height (s,y)

theorem slice_smooth (s : ℝ) : ContDiff ℝ ∞ (c.slice s) :=
  c.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem base_mem (y : Plane) : base c.Q y ∈ planeAt w := by
  rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm,
    ← c.vertical]
  exact (show base c.Q y ∈ {x | ⟪x,euclideanOperator c.Q (axis 2)⟫ = 0} by
    rw [← EntireGraph.base_range c.orthogonal]; exact ⟨y,rfl⟩)

def horizontal : Plane →ₗᵢ[ℝ] planeAt w where
  toLinearMap := ((euclideanOperator c.Q).toLinearMap.comp (pointMap.toLinearMap.comp
    (LinearMap.inl ℝ Plane ℝ))).codRestrict _ (c.base_mem)
  norm_map' y := by
    change ‖euclideanOperator c.Q (Parabolic.Graph.point y 0)‖ = _
    rw [Local.norm_map c.orthogonal,GlobalHeight.norm_horizontal]

def L : Plane ≃ₗᵢ[ℝ] planeAt w :=
  LinearIsometryEquiv.ofSurjective c.horizontal (by
    intro x
    have hx : x.val ∈ Set.range (base c.Q) := by
      rw [EntireGraph.base_range c.orthogonal,c.vertical]
      change ⟪x.val,w.val⟫ = 0
      rw [real_inner_comm,← Submodule.mem_orthogonal_singleton_iff_inner_right,
        ← Angular.planeAt_eq]
      exact x.property
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩)

def physicalHeight (z : ℝ × planeAt w) := c.height (z.1,c.L.symm z.2)

theorem physical_smooth : ContDiff ℝ ∞ c.physicalHeight :=
  c.smooth.comp (contDiff_fst.prodMk (c.L.symm.contDiff.comp contDiff_snd))

theorem physical_speed (s : ℝ) (y : planeAt w) :
    deriv (fun t => c.physicalHeight (t,y)) s ∈ Icc (1/2) (3/2) :=
  c.speed s (c.L.symm y)

theorem physical_slope (s : ℝ) (y : planeAt w) :
    ‖fderiv ℝ (fun z => c.physicalHeight (s,z)) y‖ ≤ 1/2 := by
  let L := c.L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((c.slice_smooth s).differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt
  change ‖fderiv ℝ (c.slice s ∘ L) y‖ ≤ _
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [ContinuousLinearMap.comp_apply,← c.L.symm.norm_map v]
  exact (fderiv ℝ (c.slice s) _).le_of_opNorm_le (c.slope _ _) _

theorem formula (s : ℝ) (y : Plane) :
    c.chart (s,y) = (c.L y).val + c.physicalHeight (s,c.L y) • w.val := by
  rw [c.graph,EntireGraph.graph_eq,c.vertical,physicalHeight,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem inverse_level (x : X) : (c.chart.symm x).1 = u (x,w) := by
  rw [← c.level,c.chart.apply_symm_apply]

theorem range (s : ℝ) :
    EntireGraph.P c.Q (c.slice s) = {x | u (x,w) = s} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change u (F c.Q (fun z => c.height (s,z)) y,w) = s
    rw [← c.graph,c.level]
  intro hx
  have he : (s,(c.chart.symm x).2) = c.chart.symm x :=
    Prod.ext ((show u (x,w) = s from hx).symm.trans (c.inverse_level x).symm) rfl
  refine ⟨(c.chart.symm x).2,?_⟩
  change F c.Q (fun z => c.height (s,z)) _ = x
  rw [← c.graph,he,c.chart.apply_symm_apply]

def gamma (g : Field) (s : ℝ) := induced c.Q g (c.slice s)

def density (g : Field) (s : ℝ) := rho c.Q g (c.slice s)

theorem pullback (g : Field) (s : ℝ) (y v z : Plane) :
    form (c.gamma g s y) v z = form (g (c.chart (s,y)))
      (fderiv ℝ (fun t => c.chart (s,t)) y v)
      (fderiv ℝ (fun t => c.chart (s,t)) y z) := by
  simp_rw [c.graph s]
  exact EntireGraph.pullback (c.slice_smooth s) c.Q g y v z

end Coordinates

namespace GraphData
variable (d : GraphData g u) (w : Sphere) (s : ℝ)

theorem level_eq : (d.phase w).level s =
    EntireGraph.P (d.coords w).Q ((d.coords w).slice s) := by
  rw [(d.coords w).range]
  exact Set.ext fun _ => and_iff_right (mem_univ _)

theorem gamma_positive (y : Plane) : ((d.coords w).gamma g s y).PosDef :=
  EntireGraph.induced_pos (d.coords w).orthogonal d.metric.positive _ _

theorem density_eq (y : Plane) :
    (d.coords w).density g s y = Real.sqrt ((d.coords w).gamma g s y).det := rfl

abbrev M {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (F : X → E) :=
  d.toRegular.leafNorm w p F

end GraphData

def LpG {E : Type*} [NormedAddCommGroup E] (g : Field) (p : ℝ≥0∞) (F : X → E) :=
  eLpNorm F p (Continuity.dV g)

def tensorNorm {r t : ℕ} (g : Field) (F : X → ForcedStrip.AmbientTensor r t) (x : X) :=
  ForcedStrip.Norms.length (g x) (F x)

def tangentialLength {ι : Type*} [Fintype ι] (d : Regular g u) (w : Sphere)
    (F : ι → X → ℝ) (x : X) :=
  Real.sqrt (∑ i, d.cartesian.length x (d.tangential w (F i) x) ^ 2)

end Curvature.Initial.Bounds
