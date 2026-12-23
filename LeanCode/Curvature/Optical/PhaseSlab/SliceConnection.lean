import Curvature.Geometry.AtlasConnection
import Curvature.Geometry.RegularSections
import Curvature.Geometry.Temporal.Along.Curve
import Curvature.Measure.ChartDensity.Induced
import Curvature.Optical.AngularGeometry.SlabCov
import Curvature.Optical.AngularGeometry.SlabSpace

/-!
# The slice connection of a normal slab

The connection `∇` of a slice is the Levi-Civita connection of `g_t`, and the derivative of a
field along a curve in the slice is taken within the parameter interval, also at its endpoints.
On slice fields the orthogonal projection of `𝐃_X Y` to `TΣ_t` is the slice component of
`𝐃_X Y`, and for a slice vector X it equals `∇_X Y`. This compares the spatial Koszul terms of
the normal metric at each time, the included endpoints too.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Atlas (coefficients differential coefficients_apply vectorCoords vectorCoords_apply)
open Chart (Form Lin christoffel koszul koszul_apply christoffel_apply)
open ClosedData (coords)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)

local notation "𝓢" => 𝓘(ℝ,E)

/-- The part `∇^E_X Y` of `𝐃_X Y` tangent to the slice, for a slice field Y. -/
def covE (p : ℝ × M) (Y : ℝ × M → E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ ℝ E).comp (D.cov p fun q => ((0:ℝ),Y q))

/-- `(0,∇^E_X Y)` is the orthogonal projection of `𝐃_X Y`. -/
theorem covE_projection {p : ℝ × M} (hp : p.1 ∈ J.carrier) (Y : ℝ × M → E) (X : ℝ × E) :
    ((0:ℝ),covE D p Y X) = D.cov p (fun q => ((0:ℝ),Y q)) X +
      D.metric p (D.cov p (fun q => ((0:ℝ),Y q)) X) (D.T p) • D.T p := by
  have hn := (D.positive p.1 hp p.2).ne'
  set Z := D.cov p (fun q => ((0:ℝ),Y q)) X
  have hT : D.metric p Z (D.T p) = -(D.n p * Z.1) := by
    refine (D.metric_apply p Z (D.T p)).trans ?_
    change -(D.n p)^2 * Z.1 * (D.n p)⁻¹ + D.slice p Z.2 0 = _
    rw [map_zero]
    field_simp
    ring
  refine Prod.ext ?_ ?_
  · change (0:ℝ) = Z.1 + D.metric p Z (D.T p) * (D.n p)⁻¹
    rw [hT]
    field_simp
    ring
  · change Z.2 = Z.2 + D.metric p Z (D.T p) • (0:E)
    rw [smul_zero,add_zero]

section Coefficients

variable {χ : OpenPartialHomeomorph M E} {z : ℝ × E}

/-- The spatial derivative of the metric components in a product chart. -/
theorem metricIn_deriv (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target)
    (u v w : E) :
    fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z ((0:ℝ),u) ((0:ℝ),v) ((0:ℝ),w) =
      fderiv ℝ (coefficients χ (D.h z.1)) z.2 u v w := by
  have hd : DifferentiableWithinAt ℝ (D.metricIn χ) (side J.carrier E) z :=
    (((((D.smooth_lapseIn hz hχ).pow 2).neg.smul contDiffWithinAt_const).add
      (contDiffWithinAt_const.clm_comp ((D.smooth_spatialIn hz hχ).clm_comp
        contDiffWithinAt_const))).differentiableWithinAt (by simp))
  have hs : DifferentiableAt ℝ (coefficients χ (D.h z.1)) z.2 := by
    have h := ((D.smooth_spatialIn hz hχ).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hc := h.comp (f := fun y : E => (z.1,y)) (s := univ) z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt fun y _ => ⟨hz.1,mem_univ _⟩
    exact (hasFDerivWithinAt_univ.mp hc).differentiableAt
  have h₁ : HasFDerivAt (fun y : E => D.metricIn χ (z.1,y) ((0:ℝ),v) ((0:ℝ),w))
      ((((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),w)).comp
        (ContinuousLinearMap.apply ℝ (Lin (ℝ × E) ℝ) ((0:ℝ),v))).comp
          (fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z)).comp (.inr ℝ ℝ E)) z.2 := by
    have hc := hd.hasFDerivWithinAt.comp (f := fun y : E => (z.1,y)) (s := univ) z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt fun y _ => ⟨hz.1,mem_univ _⟩
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),w)).comp
      (ContinuousLinearMap.apply ℝ (Lin (ℝ × E) ℝ) ((0:ℝ),v))).hasFDerivAt.comp z.2
        (hasFDerivWithinAt_univ.mp hc)
  have h₂ : HasFDerivAt (fun y : E => coefficients χ (D.h z.1) y v w)
      (((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (Lin E ℝ) v)).comp
        (fderiv ℝ (coefficients χ (D.h z.1)) z.2)) z.2 :=
    HasFDerivAt.comp (g := ((ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (Lin E ℝ) v))) z.2
        ((ContinuousLinearMap.apply ℝ ℝ w).comp
          (ContinuousLinearMap.apply ℝ (Lin E ℝ) v)).hasFDerivAt hs.hasFDerivAt
  have he : (fun y : E => D.metricIn χ (z.1,y) ((0:ℝ),v) ((0:ℝ),w)) =
      fun y => coefficients χ (D.h z.1) y v w := by
    funext y
    rw [D.metricIn_apply]
    simp [spatialIn]
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) u

/-- The spatial connection coefficients of the normal metric are those of the slice. -/
theorem Γ_slice (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target) (u v : E) :
    (D.ΓIn χ z ((0:ℝ),u) ((0:ℝ),v)).2 = christoffel (coefficients χ (D.h z.1)) z.2 u v := by
  have hi := D.metricIn_invertible hz hχ
  have hp : ∀ w, w ≠ 0 → 0 < D.spatialIn χ z w w := D.spatialIn_pos hz hχ
  have hs : (D.spatialIn χ z).IsInvertible :=
    Chart.Form.invertible_of_injective fun a b hab => by
      by_contra hne
      have h := hp (a-b) (sub_ne_zero.mpr hne)
      have h0 : D.spatialIn χ z (a-b) = 0 := by rw [map_sub,hab,sub_self]
      rw [h0,zero_apply] at h
      exact lt_irrefl _ h
  refine hs.injective (ContinuousLinearMap.ext fun w => ?_)
  have h₁ : D.spatialIn χ z (D.ΓIn χ z ((0:ℝ),u) ((0:ℝ),v)).2 w =
      D.metricIn χ z (D.ΓIn χ z ((0:ℝ),u) ((0:ℝ),v)) ((0:ℝ),w) := by
    rw [D.metricIn_apply]
    simp
  have h₂ : D.metricIn χ z (D.ΓIn χ z ((0:ℝ),u) ((0:ℝ),v)) =
      koszul (fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z) ((0:ℝ),u) ((0:ℝ),v) :=
    hi.self_apply_inverse _
  rw [h₁,h₂,koszul_apply,metricIn_deriv D hχ hz,metricIn_deriv D hχ hz,metricIn_deriv D hχ hz,
    christoffel_apply]
  exact ((DFunLike.congr_fun (hs.self_apply_inverse _) w).trans (koszul_apply _ _ _ _)).symm

end Coefficients

variable [IsManifold 𝓘(ℝ,E) ∞ M]

section Slice

variable {t : ℝ} (ht : t ∈ J.carrier)

/-- The slice connection `v ↦ ∇_v Y`, the Levi-Civita connection of `g_t`. -/
def nabla (Y : M → E) (x : M) : E →L[ℝ] E :=
  (D.riemannian t ht).toSmoothMetric.vectorDerivative Y x

/-- The derivative of a field along a curve in the slice, within the set A of parameters. -/
def nablaAlong (γ : ℝ → M) (Y : ℝ → E) (A : Set ℝ) (s : ℝ) : E :=
  Temporal.alongD (D.riemannian t ht).toSmoothMetric γ Y A s

end Slice

/-- On slice vectors the projected connection is the slice connection. -/
theorem covE_slice {p : ℝ × M} (hp : p.1 ∈ J.carrier) {Y : ℝ × M → E}
    (hY : SmoothVector J fun q => ((0:ℝ),Y q)) (v : E) :
    covE D p Y ((0:ℝ),v) = nabla D hp (fun x => Y (p.1,x)) p.2 v := by
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓢 ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  have hz : (coords χ p).1 ∈ J.carrier ∧ (coords χ p).2 ∈ χ.target := ⟨hp,χ.map_source hx⟩
  let Z : ℝ × M → ℝ × E := fun q => ((0:ℝ),Y q)
  let V : ∀ x : M, TangentSpace 𝓢 x := fun x => Y (p.1,x)
  have hd (w : E) : differential hχ hx w = w := congrArg Prod.snd (frame_preferred p ((0:ℝ),w))
  have hr : ContDiffWithinAt ℝ ∞ (rep χ Z) (side J.carrier E) (coords χ p) :=
    ((hY χ hχ) _ (mem_region.mpr hz)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _,hz.2⟩))
  have hc : ContDiffAt ℝ ∞ (fun y : E => (rep χ Z (p.1,y)).2) (χ p.2) := by
    have h := hr.comp (f := fun y : E => (p.1,y)) (s := univ) (χ p.2)
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id) fun y _ => ⟨hp,mem_univ _⟩
    exact contDiffAt_snd.comp _ (contDiffWithinAt_univ.mp h)
  have hD : HasFDerivAt (fun y : E => (rep χ Z (p.1,y)).2)
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        ((fderivWithin ℝ (rep χ Z) (side J.carrier E) (coords χ p)).comp (.inr ℝ ℝ E)))
      (χ p.2) := by
    have h := (hr.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
      (f := fun y : E => (p.1,y)) (s := univ) (χ p.2)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 (χ p.2)).hasFDerivWithinAt
      fun y _ => ⟨hp,mem_univ _⟩
    exact HasFDerivAt.comp (g := (ContinuousLinearMap.snd ℝ ℝ E)) (χ p.2)
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (hasFDerivWithinAt_univ.mp h)
  have he : vectorCoords χ V =ᶠ[𝓝 (χ p.2)] fun y : E => (rep χ Z (p.1,y)).2 := by
    filter_upwards [χ.open_target.mem_nhds hz.2] with y hy
    have h := vectorCoords_apply hχ (χ.map_target hy) V
    rw [χ.right_inv hy] at h
    exact h
  have hm : MDifferentiableAt 𝓢 (𝓢).tangent (T% V) p.2 :=
    ((Atlas.vectorCoords_regularAt_iff hχ hx (k := ∞) (by simp)).mp
      (hc.congr_of_eventuallyEq he)).mdifferentiableAt (by simp)
  have h := (D.riemannian p.1 hp).toSmoothMetric.vectorDerivative_inChart hχ hx hm v
  have hV : differential hχ hx (V p.2) = Y p := hd (Y p)
  rw [hd,hd,he.fderiv_eq,hD.fderiv,hV] at h
  have hv : rep χ Z (coords χ p) = ((0:ℝ),Y p) := (rep_coords hx Z).trans (frame_preferred p _)
  have hl : covE D p Y ((0:ℝ),v) =
      (fderivWithin ℝ (rep χ Z) (side J.carrier E) (coords χ p) ((0:ℝ),v)).2 +
        (D.ΓIn χ (coords χ p) ((0:ℝ),v) (rep χ Z (coords χ p))).2 := rfl
  rw [hl,hv,Γ_slice D hχ hz]
  exact h.symm

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (D : NormalSlab J V V) {t : ℝ} (ht : t ∈ J.carrier)

/-- The curve derivative in Cartesian labels, one sided at an included endpoint of A. -/
theorem nablaAlong_eq {γ Y : ℝ → V} {A : Set ℝ} {s : ℝ} (hs : s ∈ A)
    (hu : UniqueDiffWithinAt ℝ A s) (hγ : DifferentiableWithinAt ℝ γ A s)
    (hY : DifferentiableWithinAt ℝ Y A s) : nablaAlong D ht γ Y A s =
      derivWithin Y A s + christoffel (fun x => D.slice (t,x)) (γ s) (derivWithin γ A s) (Y s) := by
  have hd (a q : V) : chartD 𝓘(ℝ,V) a q = ContinuousLinearMap.id ℝ V := by
    rw [chartD,extChartAt_model_space_eq_id]
    exact mfderiv_id
  have hg := D.riemannian t ht
  have hs' : ContDiff ℝ ∞ fun x : V => D.slice (t,x) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have h := D.smooth_spatialIn (χ := chartAt V x) (z := (t,x)) ⟨ht,mem_univ _⟩
      (chart_mem_maximalAtlas x)
    have hc := h.comp (f := fun y : V => (t,y)) (s := univ) x
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id) fun y _ => ⟨ht,mem_univ _⟩
    exact (contDiffWithinAt_univ.mp hc).congr_of_eventuallyEq
      (.of_forall fun y => (coefficients_self (D.h t) x y).symm)
  have hR : MetricRepresentative 𝓘(ℝ,V) (D.h t) (γ s) (γ s) (fun x => D.slice (t,x)) univ := by
    refine ⟨mem_extChartAt_source _,mem_univ _,⟨isOpen_univ,hs'.contDiffOn,
      fun x _ u v => hg.symm x u v,fun x _ => ?_⟩,fun x _ => ?_⟩
    · exact Chart.Form.invertible_of_injective fun a b hab => by
        by_contra hne
        have h : 0 < D.slice (t,x) (a-b) (a-b) := hg.positive x _ (sub_ne_zero.mpr hne)
        have h0 : D.slice (t,x) (a-b) = 0 := by rw [map_sub,sub_eq_zero]; exact hab
        rw [h0,zero_apply] at h
        exact lt_irrefl _ h
    · ext u v
      rw [chartMetric_apply]
      simp only [hd]
      rw [extChartAt_model_space_eq_id]
      have hi : (ContinuousLinearMap.id ℝ V).inverse = .id ℝ V := ContinuousLinearMap.inverse_id
      exact (congrArg₂ (fun a b : V => D.slice (t,x) a b) (DFunLike.congr_fun hi u)
        (DFunLike.congr_fun hi v)).symm
  have h := Temporal.alongD_chart hg.toSmoothMetric (chartExtensions_of_smooth contMDiff_id) hR hs
    hu hγ.continuousWithinAt (Y := Y) (by
      rw [extChartAt_model_space_eq_id]
      exact hγ.hasDerivWithinAt) (by
      have he : Temporal.alongCoords 𝓘(ℝ,V) (γ s) γ Y = Y := by
        funext r
        rw [Temporal.alongCoords,hd]
        rfl
      rw [he]
      exact hY.hasDerivWithinAt)
  rw [hd] at h
  refine h.trans ?_
  rw [Temporal.alongCoords,hd,extChartAt_model_space_eq_id]
  rfl

end Euclidean

end Curvature.Optical.PhaseSlab
