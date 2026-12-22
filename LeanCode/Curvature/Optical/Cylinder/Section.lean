import Curvature.Optical.Cylinder.Metric
import Curvature.Optical.InducedConnection

/-!
# The intrinsic section connection

Each time slice has the induced metric and the section projection
of the spacetime connection is its Levi-Civita connection.
The section itself has no boundary, including at the time caps.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Sharp (X)
open InducedConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)
    {r : ℝ} {x : X}

local notation "P" => 𝓘(ℝ,X)
local notation "C" => 𝓘(ℝ,Base)
set_option backward.isDefEq.respectTransparency false

def leaf (r : ℝ) (x : X) := A.Φ (r,x)

theorem leaf_smooth (hr : r ∈ Icc 0 s) : ContMDiff P I ∞ (A.leaf r) :=
  A.smooth.comp_contMDiff (f := fun x => (r,x))
    (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨hr,trivial⟩

theorem leaf_push (hr : r ∈ Icc 0 s) (x : X) (v : TangentSpace P x) :
    mfderiv P I (A.leaf r) x v = A.lift (r,x) v := by
  let f := fun y : X => (r,y)
  have hd : HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const (𝕜 := ℝ) r x).prodMk (hasFDerivAt_id _)
  have hm : MapsTo f univ (domain s) := fun _ _ => ⟨hr,trivial⟩
  have hc := mfderivWithin_comp x ((A.smooth (f x) (hm (mem_univ x))).mdifferentiableWithinAt
    (by simp)) hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm
      (uniqueDiffWithinAt_univ.uniqueMDiffWithinAt)
  rw [mfderivWithin_univ,mfderivWithin_univ,mfderiv_eq_fderiv,hd.fderiv] at hc
  exact DFunLike.congr_fun hc v

theorem leaf_metric (hr : r ∈ Icc 0 s) (x : X) (v w : TangentSpace P x) :
    inducedField P I (A.leaf r) g x v w = A.γ (r,x) v w := by
  rw [inducedField_apply,A.leaf_push hr,A.leaf_push hr]
  rfl

theorem riemannian (hr : r ∈ Icc 0 s) : IsRiemannian P (inducedField P I (A.leaf r) g) := by
  apply induced_metric A.metric.toSmoothMetric (A.leaf_smooth hr)
  intro x v hv
  rw [A.leaf_metric hr]
  exact A.γ_pos ⟨hr,trivial⟩ v hv

theorem projection_eq (hr : r ∈ Icc 0 s) (x : X) (Y : TangentSpace I (A.leaf r x)) :
    A.lift (r,x) (projection (A.riemannian hr).toSmoothMetric x Y) =
      (A.screen (A.leaf r x)).proj Y := by
  have hz : (r,x) ∈ domain s := ⟨hr,trivial⟩
  obtain ⟨v,hv⟩ := (A.liftEquiv hz).surjective ((A.screen_valid _).project Y)
  have he : A.lift (r,x) v = (A.screen (A.leaf r x)).proj Y := congrArg Subtype.val hv
  rw [← he]
  apply congrArg (A.lift (r,x))
  apply (A.riemannian hr).nondegenerate x
  ext w
  rw [projection_pair,inducedField_apply,A.leaf_push hr,A.leaf_push hr,he]
  exact ((A.screen (A.leaf r x)).proj_pair Y (A.liftEquiv hz w)).symm

theorem section_connection (hr : r ∈ Icc 0 s) {Y : ∀ q : X, TangentSpace P q}
    {Z : ∀ q : M, TangentSpace I q} (hY : MDifferentiableAt P (P).tangent (T% Y) x)
    (hZ : MDifferentiableAt I I.tangent (T% Z) (A.leaf r x))
    (he : ∀ᶠ q in 𝓝 x, Z (A.leaf r q) = A.lift (r,q) (Y q)) (v : TangentSpace P x) :
    A.lift (r,x) ((A.riemannian hr).vectorDerivative Y x v) =
      A.screenDerivative Z (A.leaf r x) (A.lift (r,x) v) := by
  have he' : ∀ᶠ q in 𝓝 x, Z (A.leaf r q) = mfderiv P I (A.leaf r) q (Y q) := by
    filter_upwards [he] with q hq using hq.trans (A.leaf_push hr _ _).symm
  rw [InducedConnection.vector (A.riemannian hr).toSmoothMetric A.metric.toSmoothMetric
    (A.leaf_smooth hr) hY hZ he',A.projection_eq hr,A.leaf_push hr]
  rfl

end Curvature.Optical.Cylinder.Data
