import Curvature.ProductSlab.Completed.Leaves
import Curvature.Restart.Completed.Background.Hessian

/-!
# The weighted Laplacian of a leaf in coordinates

For `st:fd160-1:path-limit` and `st:restart:completed-wave:evolution`. With a positive weight m,
`∂_i(m√g g^{ij}∂_ju) = m√g(Δu + g^{ij}m⁻¹∂_im ∂_ju)`. In an orthonormal frame `Δu` is the trace of
the covariant Hessian and the last term is the frame product of the two differentials.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form gram traceL IsMetricOn)
open Restart.Completed (axes axes_apply inv inv_frame density covariant apply_eq_sum Positive pair
  pair_frame)
open Restart.Completed.Background (divergence_cap divergence divergence_gradient gradient_components
  hessian hessian_component)
open _root_.Curvature.Sobolev (axis)

variable {G : Space → Form Space} {u m : Space → ℝ}

theorem trace_axes (L : Space →L[ℝ] Space) : traceL L = ∑ i, L (axis i) i := by
  rw [Chart.traceL_apply,LinearMap.trace_eq_matrix_trace ℝ (axes 3),Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,axes_apply]
  rfl

/-- The covariant divergence in terms of the density. -/
theorem density_divergence (hG : IsMetricOn G univ) (hp : ∀ x, 0 < density (G x))
    {Y : Space → Space} (hY : ContDiff ℝ ∞ Y) (x : Space) : density (G x) * divergence G Y x =
      density (G x) * traceL (fderiv ℝ Y x) + fderiv ℝ (fun y => density (G y)) x (Y x) := by
  have hd : ContDiff ℝ ∞ fun y => density (G y) := contDiffOn_univ.mp (hG.density_smooth _)
  have hc : Continuous (Chart.christoffel G) :=
    (contDiffOn_univ.mp hG.smooth_christoffel).continuous
  have hD : interior (univ : Set Space) = univ := interior_univ
  have h := divergence_cap (D := univ) (g := G) (Y := Y) (V := Y) (DV := fderiv ℝ Y)
    (Γ := Chart.christoffel G) (ρ := fun y => density (G y))
    (Dρ := fderiv ℝ fun y => density (G y)) (by rw [hD,closure_univ]) (by rwa [hD])
    (EuclideanSpace.basisFun (Fin 3) ℝ) (fun x _ => hY.differentiable (by simp) x)
    hd.continuous.continuousOn (hd.continuous_fderiv (by simp)).continuousOn
    hY.continuous.continuousOn (hY.continuous_fderiv (by simp)).continuousOn hc.continuousOn
    (fun x _ => (hp x).ne') (fun x _ => ⟨rfl,rfl,rfl,rfl,rfl⟩) x (mem_univ x)
  change density (G x) * traceL (fderiv ℝ Y x + Chart.christoffel G x (Y x)) = _
  rw [h,mul_inv_cancel_left₀ (hp x).ne']

theorem weighted_laplacian (hG : IsMetricOn G univ) (hp : ∀ x, 0 < density (G x))
    (hu : ContDiff ℝ ∞ u) (hm : ContDiff ℝ ∞ m) (x : Space) :
    ∑ i, fderiv ℝ (fun y => ∑ j, m y * density (G y) * inv (G y) i j * fderiv ℝ u y (axis j)) x
        (axis i) =
      m x * density (G x) * ∑ i, ∑ j, inv (G x) i j *
        covariant G (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) x (axis i) (axis j) +
      density (G x) *
        ∑ i, ∑ j, inv (G x) i j * (fderiv ℝ m x (axis i) * fderiv ℝ u x (axis j)) := by
  set Y : Space → Space := Chart.scalarGradient G u with hYd
  have hY : ContDiff ℝ ∞ Y := contDiffOn_univ.mp
    (hG.smooth_scalarGradient (contDiffOn_univ.mpr hu))
  have hd : ContDiff ℝ ∞ fun y => density (G y) := contDiffOn_univ.mp (hG.density_smooth _)
  have hu₂ : ContDiff ℝ 2 u := contDiff_infty.mp hu 2
  have hc (y : Space) (i : Fin 3) : Y y i = ∑ j, inv (G y) i j * fderiv ℝ u y (axis j) := by
    have h := gradient_components hG u (mem_univ y) (axes 3) i
    simp only [axes_apply] at h
    exact h
  have he (i : Fin 3) :
      (fun y => ∑ j, m y * density (G y) * inv (G y) i j * fderiv ℝ u y (axis j)) =
        fun y => m y * density (G y) * Y y i := by
    funext y
    rw [hc,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hmd := (hm.differentiable (by simp) x).hasFDerivAt
  have hdd := (hd.differentiable (by simp) x).hasFDerivAt
  have hYi (i : Fin 3) : HasFDerivAt (fun y => Y y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Y x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hY.differentiable (by simp) x).hasFDerivAt
  have hs (L : Space →L[ℝ] ℝ) : ∑ i, Y x i * L (axis i) = L (Y x) := (apply_eq_sum L (Y x)).symm
  have h₁ : ∑ i, fderiv ℝ (fun y => m y * density (G y) * Y y i) x (axis i) =
      m x * density (G x) * traceL (fderiv ℝ Y x) +
        m x * fderiv ℝ (fun y => density (G y)) x (Y x) +
        density (G x) * fderiv ℝ m x (Y x) := by
    rw [trace_axes,← hs,← hs,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := ((hmd.mul hdd).mul (hYi i)).fderiv
    refine (congrArg (fun L : Space →L[ℝ] ℝ => L (axis i)) h).trans ?_
    simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
    change m x * density (G x) * (fderiv ℝ Y x (axis i)) i + _ = _
    ring
  have h₂ : ∑ i, ∑ j, inv (G x) i j * (fderiv ℝ m x (axis i) * fderiv ℝ u x (axis j)) =
      fderiv ℝ m x (Y x) := by
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₃ : ∑ i, ∑ j, inv (G x) i j *
      covariant G (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) x (axis i) (axis j) = divergence G Y x := by
    rw [divergence_gradient hG (contDiffOn_univ.mpr hu₂) (mem_univ x) (axes 3)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [axes_apply,axes_apply]
    refine congrArg (inv (G x) i j * ·) ?_
    exact hessian_component (O := ⊤) (g := G) (contDiffOn_univ.mpr hu₂)
      (mem_univ x) (ContinuousLinearMap.id ℝ ℝ) (axis i) (axis j)
  simp only [he]
  rw [h₁,h₂,h₃,mul_assoc (m x) (density (G x)) (divergence G Y x),density_divergence hG hp hY x]
  ring

/-- The metric trace of a bilinear map in an orthonormal frame. -/
theorem trace_bilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Form Space}
    {b : Basis (Fin 3) ℝ Space} (hb : Observer.OrthoFrame B.toBilinForm b)
    (P : Space →L[ℝ] Space →L[ℝ] F) :
    ∑ i, ∑ j, inv B i j • P (axis i) (axis j) = ∑ a, P (b a) (b a) := by
  have h (a : Fin 3) : P (b a) (b a) = ∑ i, ∑ j, (b a i * b a j) • P (axis i) (axis j) := by
    conv_lhs => rw [apply_eq_sum P (b a)]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply,apply_eq_sum (P (axis i)) (b a),Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  simp_rw [h,inv_frame hb,Finset.sum_smul]
  rw [Finset.sum_comm (γ := Fin 3)]
  conv_rhs => rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
  exact Finset.sum_comm

end Curvature.ProductSlab
