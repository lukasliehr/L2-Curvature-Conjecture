import Curvature.Geometry.Optical
import Curvature.Optical.AngularGeometry.PhaseFields

/-!
# Comparison with the normal product on the open time interior

For `st:fm114-1:geometry`. On the open time interior the connection and the second form of the
slab are those of the Lorentzian manifold `(I° × Σ,-n²dt²+g)`. At each angle the phase is a
positive optical function there, with the same null lapse and the same null vectors.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Atlas (differential vectorCoords vectorCoords_apply coefficients)
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalFoliation (box box_atlas box_deriv box_source)
open scoped NormalFoliation

namespace NormalSlab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "𝓐" => 𝓘(ℝ,ℝ × E)

/-- A point of the open time interior as a point of the slab. -/
def slabPoint (q : times J × M) : ℝ × M := (q.1,q.2)

omit [TopologicalSpace M] in
theorem slabPoint_interior (q : times J × M) : (slabPoint q).1 ∈ interior J.carrier := q.1.2

variable (D : NormalSlab J E M)

theorem ambient_metric (q : times J × M) (X Y : ℝ × E) :
    D.ambient.metric q X Y = D.metric (slabPoint q) X Y :=
  (D.ambient.metric_apply q X Y).trans (D.metric_apply (slabPoint q) X Y).symm

theorem ambient_T (q : times J × M) : D.ambient.T q = D.T (slabPoint q) := by
  change (D.n (slabPoint q))⁻¹ • ((1:ℝ),(0:E)) = _
  rw [Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The metric of the open product in a product chart. -/
private theorem box_metric {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (s : times J) : EqOn (coefficients (box s χ) D.ambient.metric) (D.metricIn χ)
      (box s χ).target := fun w hw =>
  ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    (D.ambient.box_formula s hχ hw u v).trans (D.metricIn_apply χ w u v).symm

/-- The connection of the open product is the one-sided connection of the slab. -/
theorem ambient_derivative {Y : TangentField (ℝ × E) (times J × M)} {Y' : ℝ × M → ℝ × E}
    (h : ∀ q, Y q = Y' (slabPoint q)) {q : times J × M}
    (hY : MDifferentiableAt 𝓐 (𝓐).tangent (T% Y) q) (u : ℝ × E) :
    D.ambient.smooth.vectorDerivative Y q u = D.cov (slabPoint q) Y' u := by
  let χ := preferred (E := E) (slabPoint q)
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas (slabPoint q)
  have hq : q ∈ (box q.1 χ).source := by
    rw [box_source]
    exact ⟨mem_univ _,preferred_source (slabPoint q)⟩
  have hb := box_atlas q.1 hχ
  have hd (v : ℝ × E) : differential hb hq v = v :=
    (box_deriv q.1 hχ hq v).trans (frame_preferred (slabPoint q) v)
  have hz : coords χ (slabPoint q) ∈ (D.chart hχ (isOpen_univ (X := ℝ))).interiorSet := by
    refine ⟨?_,mem_univ _,χ.map_source (preferred_source (slabPoint q))⟩
    rw [show (D.chart hχ (isOpen_univ (X := ℝ))).S = J.carrier ×ˢ univ from rfl,interior_prod_eq]
    exact ⟨slabPoint_interior q,by simp⟩
  have ht := (box q.1 χ).open_target.mem_nhds ((box q.1 χ).map_source hq)
  have hr : vectorCoords (box q.1 χ) Y =ᶠ[𝓝 (coords χ (slabPoint q))] rep χ Y' := by
    filter_upwards [ht] with w hw
    obtain ⟨r,hr,rfl⟩ := (box q.1 χ).surjOn hw
    refine (vectorCoords_apply hb hr Y).trans ((box_deriv q.1 hχ hr _).trans ?_)
    have hx : (slabPoint r).2 ∈ χ.source := by
      rw [box_source] at hr
      exact hr.2
    exact (congrArg (frame χ (slabPoint r)) (h r)).trans (rep_coords hx Y').symm
  have hc : Chart.christoffel (coefficients (box q.1 χ) D.ambient.metric) (coords χ (slabPoint q)) =
      D.ΓIn χ (coords χ (slabPoint q)) := by
    have hg : coefficients (box q.1 χ) D.ambient.metric =ᶠ[𝓝 (coords χ (slabPoint q))]
        D.metricIn χ := by
      filter_upwards [ht] with w hw using D.box_metric hχ q.1 hw
    rw [Chart.christoffel,hg.eq_of_nhds,hg.fderiv_eq]
    exact ((D.chart hχ (isOpen_univ (X := ℝ))).Γ_interior hz).symm
  have hS : side J.carrier E ∈ 𝓝 (coords χ (slabPoint q)) := by
    rw [mem_nhds_prod_iff]
    exact ⟨J.carrier,mem_interior_iff_mem_nhds.mp (slabPoint_interior q),univ,univ_mem,
      fun _ hw => ⟨hw.1,mem_univ _⟩⟩
  let A : Lin (ℝ × E) (ℝ × E) := fderiv ℝ (vectorCoords (box q.1 χ) Y) (coords χ (slabPoint q))
  let Γ := Chart.christoffel (coefficients (box q.1 χ) D.ambient.metric) (coords χ (slabPoint q))
  have H : D.ambient.smooth.vectorDerivative Y q u = A u + Γ u (Y' (slabPoint q)) :=
    ((hd _).symm.trans (D.ambient.smooth.vectorDerivative_inChart hb hq hY u)).trans
      (congrArg₂ (fun a b => A a + Γ a b) (hd u) ((hd (Y q)).trans (h q)))
  have hA : A = fderivWithin ℝ (rep χ Y') (side J.carrier E) (coords χ (slabPoint q)) :=
    (hr.fderiv_eq (𝕜 := ℝ)).trans (fderivWithin_of_mem_nhds hS).symm
  have hv : rep χ Y' (coords χ (slabPoint q)) = Y' (slabPoint q) :=
    (rep_coords (preferred_source (slabPoint q)) Y').trans (frame_preferred (slabPoint q) _)
  rw [H,hA,show Γ = _ from hc,← hv]
  rfl

/-- The second form of the slices of the open product. -/
theorem ambient_second (t : times J) (x : M) (X Y : E) :
    D.ambient.second t x X Y = D.k (t,x) X Y := by
  rw [D.ambient.second_apply t x X Y,D.k_apply]
  have h := D.ambient_derivative (Y := D.ambient.T) (Y' := D.T) D.ambient_T (q := (t,x))
    (D.ambient.T_smooth.mdifferentiable (by simp) (t,x)) (0,X)
  exact congrArg Neg.neg ((congrArg (fun v => D.ambient.metric (t,x) v (0,Y)) h).trans
    (D.ambient_metric (t,x) _ _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The box chart at a point of the open product, with its neighborhood in the slab. -/
private theorem box_point (q : times J × M) :
    q ∈ (box q.1 (preferred (E := E) (slabPoint q))).source ∧
      region J (preferred (E := E) (slabPoint q)) ∈
        𝓝 (coords (preferred (E := E) (slabPoint q)) (slabPoint q)) := by
  refine ⟨?_,?_⟩
  · rw [box_source]
    exact ⟨mem_univ _,preferred_source (slabPoint q)⟩
  · refine Filter.inter_mem ?_
      ((isOpen_univ.prod (preferred (E := E) (slabPoint q)).open_target).mem_nhds
      ⟨mem_univ _,(preferred (E := E) (slabPoint q)).map_source (preferred_source (slabPoint q))⟩)
    rw [mem_nhds_prod_iff]
    exact ⟨J.carrier,mem_interior_iff_mem_nhds.mp (slabPoint_interior q),univ,univ_mem,
      fun _ hw => ⟨hw.1,mem_univ _⟩⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] in
private theorem box_function (f : ℝ × M → F) (q : times J × M) :
    (fun q : times J × M => f (slabPoint q)) =ᶠ[𝓝 q]
      coord (preferred (E := E) (slabPoint q)) f ∘
        (box q.1 (preferred (E := E) (slabPoint q))) := by
  filter_upwards [(box q.1 (preferred (E := E) (slabPoint q))).open_source.eventually_mem
    (box_point q).1] with r hr
  rw [box_source] at hr
  exact (coord_apply (χ := preferred (E := E) (slabPoint q)) (p := slabPoint r) hr.2 f).symm

omit [FiniteDimensional ℝ E] in
/-- A smooth function on the slab is smooth on the open product. -/
theorem open_smooth {f : ℝ × M → F} (hf : SmoothFunction J E f) :
    ContMDiff 𝓐 𝓘(ℝ,F) ∞ (fun q : times J × M => f (slabPoint q)) := by
  intro q
  have hχ : preferred (slabPoint q) ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas (slabPoint q)
  have ht := (hf _ hχ).contDiffAt (box_point (E := E) q).2
  exact (ht.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas (box_atlas q.1 hχ)
    (box_point (E := E) q).1)).congr_of_eventuallyEq (box_function f q)

omit [FiniteDimensional ℝ E] in
/-- Its differential on the open product is the differential on the slab. -/
theorem open_diff {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) (q : times J × M) (X : ℝ × E) :
    mvfderiv 𝓐 (fun q : times J × M => f (slabPoint q)) q X = diff J f (slabPoint q) X := by
  have hχ : preferred (slabPoint q) ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas (slabPoint q)
  have hb := box_atlas q.1 hχ
  have hq := (box_point (E := E) q).1
  have hr := (box_point (E := E) q).2
  have ht := (hf _ hχ).contDiffAt hr
  have h := act_coord hb hq (box_function f q) (ht.differentiableAt (by simp)) (fun _ => X)
  have hd : differential hb hq X = X :=
    (box_deriv q.1 hχ hq X).trans (frame_preferred (slabPoint q) X)
  have he : fderivWithin ℝ (coord (preferred (slabPoint q)) f) (side J.carrier E)
      (coords (preferred (slabPoint q)) (slabPoint q)) =
        fderiv ℝ (coord (preferred (slabPoint q)) f)
          (coords (preferred (slabPoint q)) (slabPoint q)) :=
    fderivWithin_of_mem_nhds (mem_of_superset hr inter_subset_left)
  exact h.trans ((congrArg (fderiv ℝ (coord (preferred (slabPoint q)) f)
    (coords (preferred (slabPoint q)) (slabPoint q))) hd).trans (DFunLike.congr_fun he.symm X))

/-- The restriction of a vector field to the open product. -/
def openField (Y : ℝ × M → ℝ × E) : TangentField (ℝ × E) (times J × M) := fun q => Y (slabPoint q)

/-- A smooth vector field on the slab is smooth on the open product. -/
theorem open_section {Y : ℝ × M → ℝ × E} (hY : SmoothVector J Y) :
    ContMDiff 𝓐 (𝓐).tangent ∞ (T% (openField (J := J) Y)) := by
  intro q
  have hχ : preferred (slabPoint q) ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas (slabPoint q)
  have hb := box_atlas q.1 hχ
  have hq := (box_point (E := E) q).1
  refine (Atlas.vectorCoords_regularAt_iff hb hq (by simp)).mp ?_
  refine ((hY _ hχ).contDiffAt (box_point (E := E) q).2).congr_of_eventuallyEq ?_
  filter_upwards [(box q.1 (preferred (slabPoint q))).open_target.mem_nhds
    ((box q.1 (preferred (slabPoint q))).map_source hq)] with w hw
  obtain ⟨r,hr,rfl⟩ := (box q.1 (preferred (slabPoint q))).surjOn hw
  refine (vectorCoords_apply hb hr _).trans ((box_deriv q.1 hχ hr _).trans ?_)
  rw [box_source] at hr
  exact (rep_coords (χ := preferred (slabPoint q)) (p := slabPoint r) hr.2 Y).symm

/-- The connection of the open product on a smooth field of the slab. -/
theorem open_derivative {Y : ℝ × M → ℝ × E} (hY : SmoothVector J Y) (q : times J × M)
    (X : ℝ × E) : D.ambient.smooth.vectorDerivative (openField Y) q X = D.cov (slabPoint q) Y X :=
  D.ambient_derivative (fun _ => rfl) ((open_section hY).mdifferentiable (by simp) q) X

end NormalSlab
end Curvature.Optical.AngularGeometry
