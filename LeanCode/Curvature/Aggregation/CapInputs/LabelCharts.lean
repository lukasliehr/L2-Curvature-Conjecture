import Curvature.Aggregation.SignedPrefix.Charts
import Curvature.TransportCap.Products

/-!
# Whole-plane section labels

The label coordinates `z = (v,y)` of Definition `st:fm137-1:physical-cap-input`. On every slice they
are a diffeomorphism onto `ℝ × ℝ²` whose first component is the phase, and `∂_t` in the labels is
`n L`. Only the metric of the sections is compared with the Euclidean metric in `y`, so the charts
of `TransportCap` are a special case. The slab volume has the density `n b J` in `dt dv dy`, where
`dA_t = J dy` and `K⁻¹ ≤ J ≤ K`.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.Buffer (gram gram_bounds areaMatrix_apply level_area lintegral_push)
open Optical.NormalizedPhase (AngularBasis SmoothAngles)
open Strategy.Provisional (planeCoordinates)
open TransportCap

variable {J : Time.Domain}

/-- Coordinates `(v,y)` on every slice whose first component is the given function, transported by
`n L`. The metric of the sections is between `K⁻¹I₂` and `K I₂` in `y`. -/
structure LabelChart (D : NormalSlab J Space Space) (v : ℝ × Space → ℝ) (K : ℝ) where
  y : ℝ → Space → Plane
  x : ℝ → ℝ × Plane → Space
  smooth_y : ∀ t ∈ J.carrier, ContDiff ℝ ∞ (y t)
  smooth_x : ∀ t ∈ J.carrier, ContDiff ℝ ∞ (x t)
  left : ∀ t ∈ J.carrier, ∀ q, x t (v (t,q),y t q) = q
  level : ∀ t ∈ J.carrier, ∀ z, v (t,x t z) = z.1
  right : ∀ t ∈ J.carrier, ∀ z, y t (x t z) = z.2
  metric : ∀ t ∈ J.carrier, ∀ (z : ℝ × Plane) (w : Plane),
    K⁻¹ * ‖w‖ ^ 2 ≤ D.slice (t,x t z) (fderiv ℝ (x t) z (0,w)) (fderiv ℝ (x t) z (0,w)) ∧
      D.slice (t,x t z) (fderiv ℝ (x t) z (0,w)) (fderiv ℝ (x t) z (0,w)) ≤ K * ‖w‖ ^ 2
  ray : ∀ z, ∀ t ∈ J.carrier, HasDerivWithinAt (fun r => x r z)
    (D.n (t,x t z) • direction D v (t,x t z)) J.carrier t

namespace LabelChart

variable {D : NormalSlab J Space Space} {v : ℝ × Space → ℝ} {K t : ℝ}

/-- The charts of `TransportCap`, whose full metric is compared, are label charts. -/
def ofRays (c : RayChart D v K) : LabelChart D v K where
  y := c.y
  x := c.x
  smooth_y := c.smooth_y
  smooth_x := c.smooth_x
  left := c.left
  level := c.level
  right := c.right
  metric _ ht z w := c.toSliceChart.tangent_bounds ht z w
  ray := c.ray

variable (c : LabelChart D v K)

/-- The point of the slab with the time `t` and the labels `z`. -/
def point (q : ℝ × (ℝ × Plane)) : ℝ × Space := (q.1,c.x q.1 q.2)

/-- The differential of the parametrization of a section by `y`. -/
def tangent (t : ℝ) (z : ℝ × Plane) : Plane →L[ℝ] Space :=
  (fderiv ℝ (c.x t) z).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- The area density `J = √det((∂_y x)^* g_t ∂_y x)`. -/
def areaDensity (t : ℝ) (z : ℝ × Plane) : ℝ :=
  √(gram (D.slice (t,c.x t z)) (c.tangent t z)).det

/-- The density `n b J` of the spacetime volume in `dt dz`. -/
def density (q : ℝ × (ℝ × Plane)) : ℝ :=
  D.n (c.point q) * TransportCap.lapse D v (c.point q) * c.areaDensity q.1 q.2

/-- The diffeomorphism of the labels onto the slice at a time of the slab. -/
def diffeo (hv : ContDiff ℝ ∞ fun q => v (t,q)) (ht : t ∈ J.carrier) :
    (ℝ × Plane) ≃ₘ[ℝ] Space where
  toFun := c.x t
  invFun q := (v (t,q),c.y t q)
  left_inv z := Prod.ext (c.level t ht z) (c.right t ht z)
  right_inv := c.left t ht
  contMDiff_toFun := (c.smooth_x t ht).contMDiff
  contMDiff_invFun := (hv.prodMk (c.smooth_y t ht)).contMDiff

theorem tangent_deriv (ht : t ∈ J.carrier) (s : ℝ) (y : Plane) :
    HasFDerivAt (fun y : Plane => c.x t (s,y)) (c.tangent t (s,y)) y :=
  ((c.smooth_x t ht).differentiable (by simp) (s,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)

/-- The area density is between `K⁻¹` and `K`. -/
theorem areaDensity_bounds (hK : 1 ≤ K) (ht : t ∈ J.carrier) (z : ℝ × Plane) :
    K⁻¹ ≤ c.areaDensity t z ∧ c.areaDensity t z ≤ K := by
  have h0 : 0 ≤ K := zero_le_one.trans hK
  have hs : √K ^ 2 = K := Real.sq_sqrt h0
  have h := (gram_bounds (D.slice (t,c.x t z)) (c.tangent t z)
    (fun u w => slice_symm D (p := (t,c.x t z)) ht u w) (Real.one_le_sqrt.mpr hK)
    (by rw [hs]; exact c.metric t ht z)).2
  rwa [hs] at h

theorem areaDensity_pos (hK : 1 ≤ K) (ht : t ∈ J.carrier) (z : ℝ × Plane) :
    0 < c.areaDensity t z :=
  (inv_pos.mpr (zero_lt_one.trans_le hK)).trans_le (c.areaDensity_bounds hK ht z).1

/-- The section area in the labels is `dA_t = J dy`. -/
theorem area_eq (h : Regular D v) (ht : t ∈ J.carrier) (s : ℝ) : TransportCap.area D v t s =
    ((volume : Measure Plane).withDensity fun y => ENNReal.ofReal (c.areaDensity t (s,y))).map
      fun y => c.x t (s,y) := by
  have hv : ContDiff ℝ ∞ fun q => v (t,q) := (PositivePhase.slice_smooth h.smooth ht).contDiff
  rw [TransportCap.area,dif_pos ⟨ht,h⟩]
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
    (hf : Measurable f) : ∫⁻ x, f x ∂TransportCap.area D v t s =
      ∫⁻ y, ENNReal.ofReal (c.areaDensity t (s,y)) * f (c.x t (s,y)) := by
  rw [c.area_eq h ht s]
  have hs : Continuous fun y : Plane => (s,y) := by fun_prop
  exact lintegral_push
    ((c.areaDensity_continuous ht).comp hs).measurable.ennreal_ofReal.aemeasurable
    ((c.smooth_x t ht).continuous.comp hs).measurable.aemeasurable hf

/-- The slice volume in the labels is `dμ_t = b J dz`. -/
theorem lintegral_slice (h : Regular D v) (ht : t ∈ J.carrier) {g : Space → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂sliceVolume D t = ∫⁻ z : ℝ × Plane,
      ENNReal.ofReal (c.areaDensity t z) *
        (g (c.x t z) * ENNReal.ofReal (TransportCap.lapse D v (t,c.x t z))) := by
  have hb : Measurable fun x : Space => ENNReal.ofReal (TransportCap.lapse D v (t,x)) :=
    (h.lapse_continuous.comp_continuous (f := fun x : Space => (t,x)) (by fun_prop)
      fun x => ⟨ht,mem_univ _⟩).measurable.ennreal_ofReal
  have hx : Measurable (c.x t) := (c.smooth_x t ht).continuous.measurable
  have hm : Measurable fun z : ℝ × Plane => ENNReal.ofReal (c.areaDensity t z) *
      (g (c.x t z) * ENNReal.ofReal (TransportCap.lapse D v (t,c.x t z))) :=
    (c.areaDensity_continuous ht).measurable.ennreal_ofReal.mul ((hg.mul hb).comp hx)
  rw [coarea_area h ht hg,Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun s => c.lintegral_section h ht s (hg.mul hb)

/-- The density of the spacetime volume is between `1/(4K)` and `2K`. -/
theorem density_bounds (hK : 1 ≤ K) {q : ℝ × (ℝ × Plane)} (ht : q.1 ∈ J.carrier)
    (hn : D.n (c.point q) ∈ Icc (1/2 : ℝ) 1)
    (hb : TransportCap.lapse D v (c.point q) ∈ Icc (1/2 : ℝ) (5/4)) :
    1 / (4 * K) ≤ c.density q ∧ c.density q ≤ 2 * K := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨h1,h2⟩ := c.areaDensity_bounds hK ht q.2
  have hi : 0 < K⁻¹ := inv_pos.mpr hK0
  have hl : 1/4 ≤ D.n (c.point q) * TransportCap.lapse D v (c.point q) := by nlinarith [hn.1,hb.1]
  have hu : D.n (c.point q) * TransportCap.lapse D v (c.point q) ≤ 2 := by
    nlinarith [hn.1,hn.2,hb.1,hb.2]
  constructor
  · calc 1 / (4 * K) = 1/4 * K⁻¹ := by rw [one_div,mul_inv]; norm_num
      _ ≤ _ := mul_le_mul hl h1 hi.le (by linarith)
  · exact mul_le_mul hu h2 (hi.le.trans h1) zero_le_two

/-! ### Mixed norms in the labels -/

variable {W : Type*} [ENorm W]

/-- The norm `‖H‖_{L^∞_z L²_t}` in the labels `z = (v,y)`. -/
def Q (H : ℝ × Space → W) : ℝ≥0∞ := mixed volume J.carrier ⊤ 2 fun q => H (c.point q)

/-- The ray norm `𝓡(H) = ‖H‖_{L²_z L^∞_t}` in the labels `z = (v,y)`. -/
def R (H : ℝ × Space → W) : ℝ≥0∞ := mixed volume J.carrier 2 ⊤ fun q => H (c.point q)

/-- The norm `‖H‖_{L²_z L¹_t}` in the labels `z = (v,y)`. -/
def one (H : ℝ × Space → W) : ℝ≥0∞ := mixed volume J.carrier 2 1 fun q => H (c.point q)

/-- The norm `‖H‖_{L^∞_y L²_t}` on the face `{v = s}`. -/
def faceQ (s : ℝ) (H : ℝ × Space → W) : ℝ≥0∞ :=
  mixed (volume : Measure Plane) J.carrier ⊤ 2 fun q => H (c.point (q.1,(s,q.2)))

/-- The norm `‖H‖_{L²_y L^∞_t}` on the face `{v = s}`. -/
def faceR (s : ℝ) (H : ℝ × Space → W) : ℝ≥0∞ :=
  mixed (volume : Measure Plane) J.carrier 2 ⊤ fun q => H (c.point (q.1,(s,q.2)))

variable {W' : Type*} [ENorm W'] {H : ℝ × Space → W} {H' : ℝ × Space → W'}

theorem Q_mono (h : ∀ p, ‖H p‖ₑ ≤ ‖H' p‖ₑ) : c.Q H ≤ c.Q H' := mixed_mono fun _ => h _

theorem R_mono (h : ∀ p, ‖H p‖ₑ ≤ ‖H' p‖ₑ) : c.R H ≤ c.R H' := mixed_mono fun _ => h _

theorem one_mono (h : ∀ p, ‖H p‖ₑ ≤ ‖H' p‖ₑ) : c.one H ≤ c.one H' := mixed_mono fun _ => h _

end LabelChart

/-- Label charts at all angles. In orthonormal bases of `θ^⊥` which are smooth on an open set of
angles the labels and the inverse charts are jointly smooth in `(t,x,θ)` up to both time faces. This
is stated without a choice of bases, through the vectors of `θ^⊥` with the coordinates `y`. -/
structure LabelCharts {D : NormalSlab J Space Space} (P : SpherePhase D) (K : ℝ) where
  chart : ∀ θ, LabelChart D (P.phase θ) K
  basis : ∀ θ, AngularBasis θ
  smooth : SmoothAngles J.carrier univ fun z : ℝ × Space × Sphere =>
    planeVector (basis z.2.2) ((chart z.2.2).y z.1 z.2.1)
  smooth_inverse : SmoothAngles J.carrier univ fun z : ℝ × (ℝ × Space) × Sphere =>
    (chart z.2.2).x z.1 (z.2.1.1,planeCoordinates (basis z.2.2) z.2.1.2)

/-- The transported charts of a signed prefix. -/
def LabelCharts.ofTransported {D : NormalSlab J Space Space} {P : SpherePhase D} {K : ℝ}
    (c : TransportedCharts P K) : LabelCharts P K where
  chart θ := .ofRays (c.chart θ)
  basis := c.basis
  smooth := c.smooth
  smooth_inverse := c.smooth_inverse

end Curvature.Aggregation.CapInputs
