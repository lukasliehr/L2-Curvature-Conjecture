import Curvature.Bel.Cuts.Data
import Curvature.Bel.Cuts.FaceDensity.Gram

/-!
# The level-chart area and the full Jacobian

For `st:fd021-1:face-density` the slice of the ambient inverse
is a parametrization in the actual level manifold. Its induced
Gram matrix is the spatial minor in the Euclidean coordinates.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Bel.Cuts.Level.Param

open Sobolev (Domain axis)
open FaceDensity (minor)
open LevelCoordinate (insert insert_axis)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Level n V} (C : L.Param) {y : Domain n}

local notation "S" => 𝓘(ℝ,Domain n)
local notation "A" => 𝓘(ℝ,Domain (n+1))

def full (y : Domain n) : Domain (n+1) →L[ℝ] Domain (n+1) :=
  L.euclidean.toContinuousLinearMap.comp ((fderiv ℝ C.e (0,y)).comp
    (insert (0 : Fin (n+1))).symm.toContinuousLinearMap)

def density (y : Domain n) : ℝ := |(C.full y).det|

def gram (y : Domain n) := minor (fun i => C.full y (axis i))

theorem density_continuous : ContinuousOn C.density C.Y := by
  have hd := C.smooth.continuousOn_fderiv_of_isOpen C.e.open_source (by simp)
  have hc : ContinuousOn C.full C.Y :=
    continuousOn_const.clm_comp ((hd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => C.zero_mem hy)).clm_comp continuousOn_const)
  exact (ContinuousLinearMap.continuous_det.comp_continuousOn hc).abs

theorem gradient_full (hy : y ∈ C.Y) (v : Domain (n+1)) :
    ⟪L.gradient (C.X y),C.full y v⟫ = v 0 := by
  let z := ((0:ℝ),y)
  have hz : z ∈ C.e.source := C.zero_mem hy
  have hv := (C.smooth.contDiffAt (C.e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hf := (L.smooth.contDiffAt (L.openW.mem_nhds (L.zeros (C.X_level hy)))).differentiableAt
    (by simp)
  let P := ContinuousLinearMap.fst ℝ ℝ (Domain n)
  have he : L.f ∘ C.e =ᶠ[𝓝 z] P :=
    (C.e.open_source.eventually_mem hz).mono fun u hu => C.level u hu
  change DifferentiableAt ℝ L.f (C.e z) at hf
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf hv,P.hasFDerivAt.fderiv] at hh
  let w := (insert (0 : Fin (n+1))).symm v
  change ⟪L.gradient (C.X y),L.euclidean (fderiv ℝ C.e z w)⟫ = _
  rw [L.gradient_apply]
  exact DFunLike.congr_fun hh w

theorem full_succ (i : Fin n) (y : Domain n) :
    C.full y (axis i.succ) = L.euclidean (fderiv ℝ C.e (0,y) (0,axis i)) := by
  have hh : (insert (0 : Fin (n+1))).symm (axis i.succ) = (0,axis i) := by
    ext <;> simp [LevelCoordinate.insert,axis]
  change L.euclidean (fderiv ℝ C.e (0,y) _) = _
  exact congrArg (fun z => L.euclidean (fderiv ℝ C.e (0,y) z)) hh

theorem embed_deriv (p : L.Z) (hy : y ∈ C.Y) (i : Fin n) :
    mfderiv S A L.embed ((C.chart p).symm y)
        (mfderiv S S (C.chart p).symm y (axis i)) = C.full y (axis i.succ) := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas (L.chart_mem C p) hy).mdifferentiableAt
    (by simp)
  have he : L.embed ∘ (C.chart p).symm =ᶠ[𝓝 y] L.euclidean ∘ C.X :=
    (C.openY.eventually_mem hy).mono fun _ hz => congrArg L.euclidean (C.lift_apply p hz)
  have hh := he.mfderiv_eq (I := S) (I' := A)
  rw [mfderiv_comp _ (L.smooth_embed.mdifferentiable (by simp) _) hd,
    mfderiv_eq_fderiv] at hh
  have hz := (C.smooth.contDiffAt (C.e.open_source.mem_nhds (C.zero_mem hy))).differentiableAt
    (by simp)
  have hi : HasFDerivAt (fun x : Domain n => ((0:ℝ),x)) (ContinuousLinearMap.inr ℝ ℝ _) y :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h : HasFDerivAt C.X ((fderiv ℝ C.e (0,y)).comp (ContinuousLinearMap.inr ℝ ℝ _)) y :=
    hz.hasFDerivAt.comp y hi
  rw [(L.euclidean.hasFDerivAt.comp y h).fderiv] at hh
  rw [C.full_succ]
  exact DFunLike.congr_fun hh (axis i)

theorem gram_eq (p : L.Z) (hy : y ∈ C.Y) :
    Chart.gram (Atlas.coefficients (C.chart p) L.metric y) (basis n).toBasis = C.gram y := by
  ext i j
  rw [Chart.gram_apply]
  simp only [basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  exact congrArg₂ (fun v w : Domain (n+1) => ⟪v,w⟫)
    (C.embed_deriv p hy i) (C.embed_deriv p hy j)

theorem gram_positive (hy : y ∈ C.Y) : 0 < (C.gram y).det := by
  let p : L.Z := ⟨C.X y,C.X_level hy⟩
  have he := L.riemannian.chart_gram_posDef (basis n)
    (MetricCoordinates.fromAtlas (L.chart_mem C p)) hy
  rw [MetricCoordinates.fromAtlas_form (L.chart_mem C p) L.metric hy,C.gram_eq p hy] at he
  exact he.det_pos

theorem density_formula (hy : y ∈ C.Y) :
    C.density y = Real.sqrt (C.gram y).det / ‖L.gradient (C.X y)‖ :=
  FaceDensity.determinant (C.full y) _ (C.gradient_full hy)
    (norm_pos_iff.mpr (L.gradient_ne (C.X_level hy))) (C.gram_positive hy)

theorem density_pos (hy : y ∈ C.Y) : 0 < C.density y := by
  rw [C.density_formula hy]
  exact div_pos (Real.sqrt_pos.mpr (C.gram_positive hy))
    (norm_pos_iff.mpr (L.gradient_ne (C.X_level hy)))

end Curvature.Bel.Cuts.Level.Param
