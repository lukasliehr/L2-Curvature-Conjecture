import Curvature.Optical.Alignment.Cap
import Curvature.Optical.Alignment.Component

/-!
# The frame components of the angular derivative on a single slice

The identity of Lemma `st:fd115-3:component-identity` for `S = 0`. It follows from the formula for
`∇_XW` on the slice, the product rule for the slice metric in the Cartesian chart and the expansion
of `∇_XE_i` in the frame.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment.CapBackground

open Angular (Space Sphere planeAt)
open Optical.AngularGeometry (one two)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form sharp)
open ScreenRules (chartNabla chartArray frame_expand frameArray_chart chartNabla_sum)

variable {Λ : ℝ} (B : CapBackground Λ) (σ : Sign) (θ : Sphere) (v : planeAt θ) (x : Space)

/-- The components `w_i = g(W,E_i)` and `N^i = g(N,E_i)` on the slice. -/
def comp (i : Fin 3) (y : Space) : ℝ := form B.g y (B.W σ θ v y) (B.E i y)
def normalComp (i : Fin 3) (y : Space) : ℝ := form B.g y (B.V σ θ y) (B.E i y)

theorem metric_on : Chart.IsMetricOn (form B.g) univ :=
  CoordinateDensity.metric_on (d := 3) B.riemannian

theorem W_smooth : ContDiff ℝ ∞ (B.W σ θ v) :=
  contMDiff_vectorSpace_iff_contDiff.mp fun y => (B.phase σ).W_section y θ v

/-- The covariant derivative of the slice in Cartesian components. -/
theorem nabla_flat {Y : Space → Space} (hY : ContDiff ℝ ∞ Y) (u : Space) :
    (B.phase σ).nabla Y x u = chartNabla (form B.g) Y x u :=
  ProductSlab.flat_derivative B.riemannian hY x u

theorem proj_idem (u : Space) : (B.phase σ).proj x θ ((B.phase σ).proj x θ u) =
    (B.phase σ).proj x θ u :=
  (B.phase σ).proj_eq x θ (((B.phase σ).form_symm x _ _).trans ((B.phase σ).proj_normal x θ u))

theorem frame_expand_slice (u : Space) : ∑ j, form B.g x u (B.E j x) • B.E j x = u :=
  frame_expand (g := form B.g) (E := B.E) (B.ortho x) u

/-- The derivative of the frame, paired with W, in terms of the connection arrays. -/
theorem frame_pair_slice (i : Fin 3) (u : Space) :
    form B.g x (B.W σ θ v x) (chartNabla (form B.g) (B.E i) x u) =
      ∑ j : Fin 3, ∑ l : Fin 3, form B.g x u (B.E j x) * B.spatialArray (j,l,i) x *
        B.comp σ θ v l x := by
  have hc (j l : Fin 3) : form B.g x (B.E l x) (chartNabla (form B.g) (B.E i) x (B.E j x)) =
      B.spatialArray (j,l,i) x :=
    ((B.phase σ).form_symm x _ _).trans (congrFun (congrFun
      (frameArray_chart B.riemannian B.smooth_E j x) l) i).symm
  conv_lhs => rw [← B.frame_expand_slice x u,chartNabla_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul]
  conv_lhs => rw [← B.frame_expand_slice x (B.W σ θ v x),map_sum,_root_.sum_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,_root_.smul_apply,smul_eq_mul,hc j l]
  change _ * (B.comp σ θ v l x * _) = _
  ring

/-- The identity of `st:fd115-3:component-identity` for `S = 0`. -/
theorem component_cap (i : Fin 3) {u : Space} (hu : form B.g x u (B.V σ θ x) = 0) :
    fderiv ℝ (B.comp σ θ v i) x u =
      B.shear σ θ v x ![u,(B.phase σ).proj x θ (B.E i x)] -
        B.kappa σ θ x ![u] * B.comp σ θ v i x -
        form B.g x u (B.W σ θ v x) * B.zeta σ θ x ![(B.phase σ).proj x θ (B.E i x)] -
        (B.chi σ θ x ![u,B.W σ θ v x] + B.second σ θ x ![u,B.W σ θ v x]) *
          B.normalComp σ θ i x +
      ∑ j : Fin 3, ∑ l : Fin 3, form B.g x u (B.E j x) * B.spatialArray (j,l,i) x *
        B.comp σ θ v l x := by
  let H := B.phase σ
  have hW : form B.g x (B.W σ θ v x) (B.V σ θ x) = 0 :=
    (H.form_symm x _ _).trans (H.W_normal x θ v)
  have h₁ : fderiv ℝ (B.comp σ θ v i) x u =
      form B.g x (chartNabla (form B.g) (B.W σ θ v) x u) (B.E i x) +
        form B.g x (B.W σ θ v x) (chartNabla (form B.g) (B.E i) x u) :=
    B.metric_on.vector_compatible (mem_univ x) u
      ((B.W_smooth σ θ v).differentiable (by simp) x) ((B.smooth_E i).differentiable (by simp) x)
  have h₂ : chartNabla (form B.g) (B.W σ θ v) x u = H.U x θ v u - H.kappa x θ u • B.W σ θ v x -
      form B.g x u (B.W σ θ v x) • sharp B.g x (H.zeta x θ) -
        H.theta x θ u (B.W σ θ v x) • B.V σ θ x :=
    (B.nabla_flat σ x (B.W_smooth σ θ v) u).symm.trans (H.nabla_angular x θ v hu)
  have hd : form B.g x (H.U x θ v u) (B.E i x) =
      B.shear σ θ v x ![u,H.proj x θ (B.E i x)] := by
    change _ = form B.g x (H.U x θ v u) (H.proj x θ (B.E i x))
    rw [← H.proj_pair x θ]
    exact congrArg (fun a : Space => form B.g x a (B.E i x)) (B.proj_idem σ θ x _).symm
  have hζ : form B.g x (sharp B.g x (H.zeta x θ)) (B.E i x) =
      B.zeta σ θ x ![H.proj x θ (B.E i x)] := by
    rw [H.form_inverse x]
    change form B.k x (H.N x θ) (H.proj x θ (B.E i x)) + H.dlog x θ (H.proj x θ (B.E i x)) =
      form B.k x (H.N x θ) (H.proj x θ (H.proj x θ (B.E i x))) +
        H.dlog x θ (H.proj x θ (H.proj x θ (B.E i x)))
    rw [B.proj_idem σ θ x]
  have ht : H.theta x θ u (B.W σ θ v x) =
      B.chi σ θ x ![u,B.W σ θ v x] + B.second σ θ x ![u,B.W σ θ v x] := by
    change _ = (H.theta x θ (H.proj x θ u) (H.proj x θ (B.W σ θ v x)) -
      form B.k x (H.proj x θ u) (H.proj x θ (B.W σ θ v x))) +
        form B.k x (H.proj x θ u) (H.proj x θ (B.W σ θ v x))
    rw [H.proj_eq x θ hu,H.proj_eq x θ hW,sub_add_cancel]
  rw [h₁,B.frame_pair_slice σ θ v x i u,h₂]
  congr 1
  rw [map_sub,map_sub,map_sub,_root_.sub_apply,_root_.sub_apply,_root_.sub_apply,map_smul,map_smul,
    map_smul,_root_.smul_apply,_root_.smul_apply,_root_.smul_apply,hd,hζ,ht]
  rfl

end Curvature.Optical.Alignment.CapBackground
