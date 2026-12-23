import Curvature.ProductSlab.Completed.CapTrace.Dictionary
import Curvature.ProductSlab.Completed.ComplexBridge
import Curvature.ProductSlab.Frame
import Curvature.Strichartz.FixedFace.Arrays

/-!
# Frame arrays on a leaf with Cartesian labels

For `st:wave:cap-trace`. A leaf of a framed spacetime is labelled by ℝ³. The projected frame is an
orthonormal basis for the induced metric. Hence the length of the array of spatial frame
derivatives is the length of the Cartesian differential measured with the inverse induced metric,
the length of the leaf Hessian is that of the covariant derivative of this differential, and the
spatial gradient of a phase has the same length as its Cartesian differential. No derivative of
the frame and no comparison with the flat metric enters.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.CapTrace

open Angular (Space)
open Chart (Form)
open FixedFace (SmoothParts)
open Parabolic.Graph (Field)
open ProductSlab (flat_hessian gradLen hessLen hessian_parts length_parts slope_frame)
open Restart.Completed (Positive axes length length₂ pair_frame pair₂_frame)
open Restart.Completed.Background (hessian)
open RicciCoordinates (field)
open Sobolev (axis)

local notation "S₃" => 𝓘(ℝ,Space)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {G : BilinearField I M} {t : M → ℝ}

/-- The induced metric of a leaf in Cartesian labels. -/
def leafForm (G : BilinearField I M) (j : Space → M) : Space → Form Space :=
  CoordinateDensity.form (d := 3) (inducedField S₃ I j G)

/-- The matrix `g_{ij}` of the induced metric in the labels. -/
def leafMatrix (G : BilinearField I M) (j : Space → M) : Field :=
  fun x => .of fun i k => leafForm G j x (axis i) (axis k)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The induced metric is the form of its matrix. -/
theorem leafForm_matrix (G : BilinearField I M) (j : Space → M) :
    leafForm G j = field (leafMatrix G j) := by
  refine funext fun x => ContinuousLinearMap.coe_injective ((axes 3).ext fun i =>
    ContinuousLinearMap.coe_injective ((axes 3).ext fun k => ?_))
  have h (l : Fin 3) : axes 3 l = axis l := by simp [axes,axis]
  rw [h,h]
  exact (RicciCoordinates.form_axis (leafMatrix G j x) i k).symm

variable (C : Connection.Setting I G t) {s : ℝ} {j : Space → M} (L : Connection.Level I S₃ t s j)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include L in
theorem leaf_scalar {f : M → ℝ} (hf : SmoothScalar I f) : ContDiff ℝ ∞ (f ∘ j) :=
  contMDiff_iff_contDiff.mp ((Coarea.scalar_contMDiff hf).comp L.smooth)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include L in
theorem leaf_smooth {φ : M → ℂ} (h : SmoothParts I φ) : ContDiff ℝ ∞ (φ ∘ j) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((leaf_scalar L h.re).prodMk (leaf_scalar L h.im))

include C L

theorem leafForm_metric : Chart.IsMetricOn (leafForm G j) univ :=
  CoordinateDensity.metric_on (d := 3) (C.spatial L)

theorem leafForm_positive (x : Space) : Positive (leafForm G j x) :=
  ⟨(leafForm_metric C L).symm x (mem_univ x),fun v hv => (C.spatial L).positive x v hv⟩

/-- The projected frame is an orthonormal basis of the induced metric. -/
theorem leaf_basis (x : Space) : ∃ b : Basis (Fin 3) ℝ Space,
    (∀ i, b i = C.leafE S₃ j i x) ∧ Observer.OrthoFrame (leafForm G j x).toBilinForm b :=
  ⟨C.leafFrame L x,C.leafFrame_apply L x,C.leafFrame_orthonormal L x⟩

theorem leaf_gradLen {f : M → ℝ} (hf : SmoothScalar I f) (x : Space) :
    gradLen C f (j x) = length (leafForm G j x) (fderiv ℝ (f ∘ j) x) := by
  obtain ⟨b,hb,ho⟩ := leaf_basis C L x
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans (pair_frame ho _ _).symm)
  rw [← C.leaf_directional L hf i x,hb,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have h : mvfderiv S₃ (f ∘ j) x = fderiv ℝ (f ∘ j) x := mfderiv_eq_fderiv
  exact congrArg (fun T : Space →L[ℝ] ℝ => T (C.leafE S₃ j i x) ^ 2) h

theorem leaf_hessLen {f : M → ℝ} (hf : SmoothScalar I f) (x : Space) :
    hessLen C f (j x) = length₂ (leafForm G j x) (hessian (leafForm G j) (f ∘ j) x) := by
  obtain ⟨b,hb,ho⟩ := leaf_basis C L x
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans (pair₂_frame ho _ _).symm)
  rw [pair_frame ho]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb,hb,C.spatialHessian_eq L hf i k x,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  exact congrArg (· ^ 2) (flat_hessian (C.spatial L) (leaf_scalar L hf) x _ _)

/-- `|∇f|` on the leaf is the length of the Cartesian differential. -/
theorem leaf_slope {f : M → ℝ} (hf : SmoothScalar I f) (x : Space) :
    Coarea.slope I G t f (j x) = length (leafForm G j x) (fderiv ℝ (f ∘ j) x) :=
  (slope_frame C f (j x)).trans (leaf_gradLen C L hf x)

section Complex

variable {φ : M → ℂ} (h : SmoothParts I φ)
include h

/-- `|∇φ|` for complex scalars. -/
theorem leaf_spatial (x : Space) : ‖spatialD C φ (j x)‖ =
    length (leafForm G j x) (fderiv ℝ (φ ∘ j) x) := by
  rw [h.spatial_norm C (j x)]
  refine Eq.trans ?_ (length_parts (leafForm_positive C L x)
    ((leaf_smooth L h).differentiable (by simp) x))
  exact congrArg₂ (fun u v : ℝ => √(u ^ 2 + v ^ 2)) (leaf_gradLen C L h.re x)
    (leaf_gradLen C L h.im x)

/-- `|∇²φ|` for complex scalars. -/
theorem leaf_hessian (x : Space) : ‖hessianD C φ (j x)‖ =
    length₂ (leafForm G j x) (hessian (leafForm G j) (φ ∘ j) x) := by
  rw [h.hessian_norm C (j x)]
  refine Eq.trans ?_ (hessian_parts (leafForm_positive C L x) (leaf_smooth L h))
  exact congrArg₂ (fun u v : ℝ => √(u ^ 2 + v ^ 2)) (leaf_hessLen C L h.re x)
    (leaf_hessLen C L h.im x)

end Complex

/-- The matrix `g_{ij}` of the induced metric is smooth and positive definite. -/
theorem leaf_matrix {g : Field} (hg : leafForm G j = field g) : Initial.Inversion.Metric g := by
  have he (x : Space) (i k : Fin 3) : leafForm G j x (axis i) (axis k) = g x i k := by
    rw [hg]
    exact RicciCoordinates.form_axis (g x) i k
  let T : Form Space →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun F := .of fun i k => F (axis i) (axis k)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hT : g = T ∘ leafForm G j := funext fun x => Matrix.ext fun i k => (he x i k).symm
  refine ⟨?_,fun x => ?_⟩
  · rw [hT]
    exact (LinearMap.toContinuousLinearMap T).contDiff.comp
      (contDiffOn_univ.mp (leafForm_metric C L).smooth)
  · refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.IsSymm.ext fun i k => ?_),fun v hv => ?_⟩
    · rw [← he,← he]
      exact (leafForm_positive C L x).symm _ _
    · have h := (leafForm_positive C L x).pos (WithLp.toLp 2 v)
        fun h => hv (congrArg (fun y : Space => y.ofLp) h)
      rw [hg] at h
      change 0 < RicciCoordinates.form (g x) _ _ at h
      rw [Parabolic.Graph.form_dot] at h
      simpa only [star_trivial] using h

end Curvature.Strichartz.CapTrace
