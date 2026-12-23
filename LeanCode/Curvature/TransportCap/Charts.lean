import Curvature.Optical.Buffer.LabelMeasures
import Curvature.TransportCap.Components
import Curvature.TransportCap.Face

/-!
# Label coordinates on the slices

The coordinates of Definition `st:fm139-1:transport-data` on a slab over `ℝ³`. At every time a
smooth diffeomorphism `x ↔ (s,y)` has the given function as its first coordinate, and the slice
metric is between `K⁻¹` and `K` times the Euclidean metric in both coordinates. Then the area of
the section `{v = s}` is `J dy` with `K⁻¹ ≤ J ≤ K`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.Buffer (gram gram_bounds gram_smooth areaMatrix_apply level_area lintegral_push)

/-- The plane of the labels `y`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {J : Time.Domain} {D : NormalSlab J Space Space} {v : ℝ × Space → ℝ} {K t : ℝ}

/-- The slice metric in the normal coordinates is smooth up to the included times. -/
theorem slice_regular (D : NormalSlab J Space Space) : Optical.Slab.Smooth J.carrier D.slice := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  have h := D.smooth_h (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)
  exact h.congr (.of_forall fun z => coefficients_self (D.h z.1) x z.2)

/-- The lapse is smooth up to the included times. -/
theorem lapse_regular (D : NormalSlab J Space Space) : Optical.Slab.Smooth J.carrier D.n := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  exact D.smooth_n (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)

theorem slice_continuousOn (D : NormalSlab J Space Space) :
    ContinuousOn D.slice (J.carrier ×ˢ univ) :=
  fun p hp => ((slice_regular D p hp).regular hp).continuousWithinAt

theorem lapse_continuousOn (D : NormalSlab J Space Space) :
    ContinuousOn D.n (J.carrier ×ˢ univ) :=
  fun p hp => ((lapse_regular D p hp).regular hp).continuousWithinAt

/-- The slice metric is between `K⁻¹I₃` and `K I₃` in the normal coordinates. -/
def Compared (D : NormalSlab J Space Space) (K : ℝ) : Prop :=
  ∀ p : ℝ × Space, p.1 ∈ J.carrier → ∀ w : Space,
    K⁻¹ * ‖w‖ ^ 2 ≤ D.slice p w w ∧ D.slice p w w ≤ K * ‖w‖ ^ 2

/-- The comparison constant is at least one. -/
theorem Compared.one_le (h : Compared D K) (ht : t ∈ J.carrier) : 1 ≤ K := by
  let e : Space := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hn : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  obtain ⟨h1,h2⟩ := h (t,0) ht e
  have h3 : 0 < D.slice (t,(0 : Space)) e e := slice_pos D (p := (t,(0 : Space))) ht
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  rw [hn,one_pow,mul_one] at h1 h2
  by_contra hK
  exact absurd (h1.trans h2)
    (not_le.mpr ((not_le.mp hK).trans ((one_lt_inv₀ (h3.trans_le h2)).mpr (not_le.mp hK))))

/-- Coordinates `(s,y)` on every slice with `s = v`. The inverse `x` is a diffeomorphism onto the
slice, and the metric in the coordinates `(s,y)` is between `K⁻¹I₃` and `K I₃`. -/
structure SliceChart (D : NormalSlab J Space Space) (v : ℝ × Space → ℝ) (K : ℝ) where
  y : ℝ → Space → Plane
  x : ℝ → ℝ × Plane → Space
  smooth_y : ∀ t ∈ J.carrier, ContDiff ℝ ∞ (y t)
  smooth_x : ∀ t ∈ J.carrier, ContDiff ℝ ∞ (x t)
  left : ∀ t ∈ J.carrier, ∀ q, x t (v (t,q),y t q) = q
  level : ∀ t ∈ J.carrier, ∀ z, v (t,x t z) = z.1
  right : ∀ t ∈ J.carrier, ∀ z, y t (x t z) = z.2
  label : ∀ t ∈ J.carrier, ∀ z w : ℝ × Plane,
    K⁻¹ * (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤
        D.slice (t,x t z) (fderiv ℝ (x t) z w) (fderiv ℝ (x t) z w) ∧
      D.slice (t,x t z) (fderiv ℝ (x t) z w) (fderiv ℝ (x t) z w) ≤
        K * (w.1 ^ 2 + ‖w.2‖ ^ 2)

namespace SliceChart

variable (c : SliceChart D v K)

/-- The diffeomorphism of the labels onto the slice at a time of the slab. -/
def diffeo (hv : ContDiff ℝ ∞ fun q => v (t,q)) (ht : t ∈ J.carrier) :
    (ℝ × Plane) ≃ₘ[ℝ] Space where
  toFun := c.x t
  invFun q := (v (t,q),c.y t q)
  left_inv z := Prod.ext (c.level t ht z) (c.right t ht z)
  right_inv := c.left t ht
  contMDiff_toFun := (c.smooth_x t ht).contMDiff
  contMDiff_invFun := (hv.prodMk (c.smooth_y t ht)).contMDiff

/-- The differential of the parametrization of a section by `y`. -/
def tangent (t : ℝ) (z : ℝ × Plane) : Plane →L[ℝ] Space :=
  (fderiv ℝ (c.x t) z).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- The area density `J = √det((∂_y x)^* g_t ∂_y x)`. -/
def areaDensity (t : ℝ) (z : ℝ × Plane) : ℝ :=
  √(gram (D.slice (t,c.x t z)) (c.tangent t z)).det

theorem tangent_deriv (ht : t ∈ J.carrier) (s : ℝ) (y : Plane) :
    HasFDerivAt (fun y : Plane => c.x t (s,y)) (c.tangent t (s,y)) y :=
  ((c.smooth_x t ht).differentiable (by simp) (s,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)

theorem tangent_bounds (ht : t ∈ J.carrier) (z : ℝ × Plane) (w : Plane) :
    K⁻¹ * ‖w‖ ^ 2 ≤ D.slice (t,c.x t z) (c.tangent t z w) (c.tangent t z w) ∧
      D.slice (t,c.x t z) (c.tangent t z w) (c.tangent t z w) ≤ K * ‖w‖ ^ 2 := by
  have h := c.label t ht z (0,w)
  rwa [zero_pow two_ne_zero,zero_add] at h

/-- The area density is between `K⁻¹` and `K`. -/
theorem areaDensity_bounds (hK : 1 ≤ K) (ht : t ∈ J.carrier) (z : ℝ × Plane) :
    K⁻¹ ≤ c.areaDensity t z ∧ c.areaDensity t z ≤ K := by
  have h0 : 0 ≤ K := zero_le_one.trans hK
  have hs : √K ^ 2 = K := Real.sq_sqrt h0
  have h := (gram_bounds (D.slice (t,c.x t z)) (c.tangent t z)
    (fun u w => slice_symm D (p := (t,c.x t z)) ht u w) (Real.one_le_sqrt.mpr hK)
    (by rw [hs]; exact c.tangent_bounds ht z)).2
  rwa [hs] at h

theorem areaDensity_pos (hK : 1 ≤ K) (ht : t ∈ J.carrier) (z : ℝ × Plane) :
    0 < c.areaDensity t z :=
  (inv_pos.mpr (zero_lt_one.trans_le hK)).trans_le (c.areaDensity_bounds hK ht z).1

/-- The section area in the labels is `dA_t = J dy`. -/
theorem area_eq (h : Regular D v) (ht : t ∈ J.carrier) (s : ℝ) : area D v t s =
    ((volume : Measure Plane).withDensity fun y => ENNReal.ofReal (c.areaDensity t (s,y))).map
      fun y => c.x t (s,y) := by
  have hv : ContDiff ℝ ∞ fun q => v (t,q) := (PositivePhase.slice_smooth h.smooth ht).contDiff
  rw [area,dif_pos ⟨ht,h⟩]
  refine (level_area (h.level ht) (c.diffeo hv ht) (c.level t ht) s).trans ?_
  refine congrArg (fun J => ((volume : Measure Plane).withDensity J).map
    fun y => c.x t (s,y)) (funext fun y => ?_)
  refine congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √A.det) ?_
  ext i k
  refine (areaMatrix_apply _ _ _ y i k).trans ?_
  change D.slice (t,c.x t (s,y)) (fderiv ℝ (fun y : Plane => c.x t (s,y)) y _)
    (fderiv ℝ (fun y : Plane => c.x t (s,y)) y _) = _
  rw [(c.tangent_deriv ht s y).fderiv]
  rfl

theorem areaDensity_continuous (ht : t ∈ J.carrier) : Continuous (c.areaDensity t) := by
  have hx := c.smooth_x t ht
  have h1 : Continuous fun z => D.slice (t,c.x t z) :=
    (((slice_regular D).spatial ht).continuous).comp hx.continuous
  have h2 : Continuous (c.tangent t) :=
    (hx.continuous_fderiv (by simp)).clm_comp continuous_const
  refine Real.continuous_sqrt.comp (Continuous.matrix_det ?_)
  exact continuous_matrix fun i k => (h1.clm_apply (h2.clm_apply continuous_const)).clm_apply
    (h2.clm_apply continuous_const)

/-- Integrals over a section in the labels. -/
theorem lintegral_section (h : Regular D v) (ht : t ∈ J.carrier) (s : ℝ) {f : Space → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂area D v t s =
      ∫⁻ y, ENNReal.ofReal (c.areaDensity t (s,y)) * f (c.x t (s,y)) := by
  rw [c.area_eq h ht s]
  have hs : Continuous fun y : Plane => (s,y) := by fun_prop
  exact lintegral_push
    ((c.areaDensity_continuous ht).comp hs).measurable.ennreal_ofReal.aemeasurable
    ((c.smooth_x t ht).continuous.comp hs).measurable.aemeasurable hf

end SliceChart

end Curvature.TransportCap
