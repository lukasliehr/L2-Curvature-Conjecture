import Curvature.Geometry.NormalWave.Coordinates
import Curvature.Optical.AngularGeometry.SlabFields

/-!
# Time derivatives and slice gradients in every product chart

For `st:fm114-1:geometry`. The differential of a function within the slab restricts to the
one-sided time derivative and to the ordinary slice differential. The dual of a covector for
`-n²dt² + h` has a time part given by its value on T and a spatial part given by the slice
metric, so that `g⁻¹(du,du) = -(Tu)² + |∇u|²`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Atlas (coefficients differential coefficients_apply vectorCoords_apply)
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} {z : ℝ × E}

local notation "𝓢" => 𝓘(ℝ,E)

theorem slice_deriv (ht : z.1 ∈ J.carrier)
    (hf : DifferentiableWithinAt ℝ f (side J.carrier E) z) :
    HasFDerivAt (fun y => f (z.1,y))
      ((fderivWithin ℝ f (side J.carrier E) z).comp (.inr ℝ ℝ E)) z.2 := by
  have h := hf.hasFDerivWithinAt.comp (f := fun y => (z.1,y)) (s := univ) z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt fun _ _ => ⟨ht,mem_univ _⟩
  exact hasFDerivWithinAt_univ.mp h

theorem time_deriv (hf : DifferentiableWithinAt ℝ f (side J.carrier E) z) :
    HasDerivWithinAt (fun s => f (s,z.2)) (fderivWithin ℝ f (side J.carrier E) z (1,0))
      J.carrier z.1 :=
  hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s,z.2)) (s := J.carrier) z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt
    fun _ hs => ⟨hs,mem_univ _⟩

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (D : NormalSlab J E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] in
theorem coords_mem (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    (coords χ p).1 ∈ J.carrier ∧ (coords χ p).2 ∈ χ.target := ⟨hp,χ.map_source hx⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [ChartedSpace E M] in
theorem coord_apply (hx : p.2 ∈ χ.source) (f : ℝ × M → F) : coord χ f (coords χ p) = f p := by
  simp [coord,coords,χ.left_inv hx]

theorem lapseIn_coords (hx : p.2 ∈ χ.source) : D.lapseIn χ (coords χ p) = D.n p :=
  coord_apply hx D.n

/-- The derivative along T in a chart. -/
theorem rate_chart (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) {f : ℝ × M → ℝ}
    (hf : DifferentiableWithinAt ℝ (coord χ f) (side J.carrier E) (coords χ p)) :
    fderivWithin ℝ (coord χ f) (side J.carrier E) (coords χ p) (D.TIn χ (coords χ p)) =
      D.rate p f := by
  have h := (time_deriv hf).derivWithin (Time.uniqueDiff J.connected (nontrivial J) _ hp)
  have he : (fun s => coord χ f (s,(coords χ p).2)) = fun s => f (s,p.2) :=
    funext fun s => by simp [coord,coords,χ.left_inv hx]
  rw [he] at h
  have hT : D.TIn χ (coords χ p) = (D.n p)⁻¹ • ((1:ℝ),(0:E)) := by
    rw [TIn,D.lapseIn_coords hx]
    simp
  rw [hT,map_smul,rate,smul_eq_mul]
  exact congrArg _ h.symm

omit [FiniteDimensional ℝ E] in
theorem frame_apply (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (X : ℝ × E) :
    frame χ p X = (X.1,differential hχ hx X.2) := rfl

theorem spatialIn_coords (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (u v : E) :
    D.spatialIn χ (coords χ p) (differential hχ hx u) (differential hχ hx v) =
      D.h p.1 p.2 u v := by
  rw [spatialIn,coords,coefficients_apply hχ hx]
  exact congrArg₂ (fun a b => D.h p.1 p.2 a b) ((differential hχ hx).symm_apply_apply u)
    ((differential hχ hx).symm_apply_apply v)

variable [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The slice gradient in a chart. -/
theorem grad_chart (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    {f : ℝ × M → ℝ}
    (hf : DifferentiableWithinAt ℝ (coord χ f) (side J.carrier E) (coords χ p)) :
    differential hχ hx (D.grad p f) = (D.spatialIn χ (coords χ p)).inverse
      ((fderivWithin ℝ (coord χ f) (side J.carrier E) (coords χ p)).comp (.inr ℝ ℝ E)) := by
  let u : M → ℝ := fun x => f (p.1,x)
  have hs : HasFDerivAt (u ∘ χ.symm) ((fderivWithin ℝ (coord χ f) (side J.carrier E)
      (coords χ p)).comp (.inr ℝ ℝ E)) (χ p.2) := slice_deriv (z := coords χ p) hp hf
  have hd : MDifferentiableAt 𝓢 𝓘(ℝ,ℝ) u p.2 := by
    refine (hs.differentiableAt.mdifferentiableAt.comp p.2
      ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,χ.left_inv hy]
  have H := (D.riemannian p.1 hp).toSmoothMetric.scalarGradient_coords hχ hx hd
  rw [vectorCoords_apply hχ hx,Chart.scalarGradient,hs.fderiv] at H
  exact H

variable [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The slice gradient is dual to the slice differential. -/
theorem grad_pair (hp : p.1 ∈ J.carrier) (f : ℝ × M → ℝ) (v : E) :
    D.h p.1 p.2 (D.grad p f) v = mvfderiv 𝓢 (fun x => f (p.1,x)) p.2 v :=
  (D.riemannian p.1 hp).toSmoothMetric.gradient_pairing _ _ _

theorem spatialIn_invertible (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target)
    (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) : (D.spatialIn χ z).IsInvertible :=
  Chart.Form.invertible_of_injective fun u v huv => by
    by_contra hne
    have he : D.spatialIn χ z (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have h := D.spatialIn_pos hz hχ (u-v) (sub_ne_zero.mpr hne)
    rw [he,zero_apply] at h
    exact h.false

/-- The metric dual of a covector. -/
theorem inverse_metricIn (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target)
    (α : Lin (ℝ × E) ℝ) : (D.metricIn χ z).inverse α =
      (-(D.lapseIn χ z)⁻¹ * α (D.TIn χ z),
        (D.spatialIn χ z).inverse (α.comp (.inr ℝ ℝ E))) := by
  have hn := (D.lapseIn_pos hz).ne'
  have hh := D.spatialIn_invertible hz hχ
  refine (D.metricIn_invertible hz hχ).injective (ContinuousLinearMap.ext fun Y => ?_)
  rw [(D.metricIn_invertible hz hχ).self_apply_inverse,metricIn_apply,hh.self_apply_inverse]
  have hT : α (D.TIn χ z) = (D.lapseIn χ z)⁻¹ * α (1,0) := by
    rw [← smul_eq_mul,← map_smul]
    simp [TIn]
  have hY : α Y = Y.1 * α (1,0) + α (0,Y.2) := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp
  rw [hT,hY,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
  field_simp

/-- The square of a covector for the inverse metric. -/
theorem cometric (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target)
    (α : Lin (ℝ × E) ℝ) : α ((D.metricIn χ z).inverse α) = -(α (D.TIn χ z))^2 +
      α (0,(D.spatialIn χ z).inverse (α.comp (.inr ℝ ℝ E))) := by
  have hn := (D.lapseIn_pos hz).ne'
  have hT : α (D.TIn χ z) = (D.lapseIn χ z)⁻¹ * α (1,0) := by
    rw [← smul_eq_mul,← map_smul]
    simp [TIn]
  have hY (Y : ℝ × E) : α Y = Y.1 * α (1,0) + α (0,Y.2) := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp
  rw [D.inverse_metricIn hχ hz,hY,hT]
  ring

end Curvature.Optical.AngularGeometry.NormalSlab
