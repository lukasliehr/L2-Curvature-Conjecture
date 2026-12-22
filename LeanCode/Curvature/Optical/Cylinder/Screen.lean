import Curvature.Optical.Cylinder.Connection
import Curvature.Optical.Cylinder.Normal

/-!
# Screen derivatives and moving inputs

For `st:first-optical:cylinder` the screen derivative of a section along
the cylinder is the screen projection of its full ambient derivative.
A one-form evaluated on a moving argument obeys the product rule, which
applies to the push forward and to the isometry of the cylinder.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

theorem full_eval (hz : z ∈ D) {U : A.OneForm}
    (hu : DifferentiableWithinAt ℝ (A.formComponents (A.Φ z) U) D z)
    {Y : Base → Base} (hy : DifferentiableWithinAt ℝ Y D z) (V : Base) :
    A.full (fun y => U y (Y y)) z V =
      A.full (fun y => U y (Y z)) z V + U z (fderivWithin ℝ Y D z V) := by
  let L := A.formComponents (A.Φ z) U
  have he : DifferentiableWithinAt ℝ L D z := hu
  have ha : A.ambient (fun y => U y (Y y)) z V =
      A.ambient (fun y => U y (Y z)) z V + L z (fderivWithin ℝ Y D z V) := by
    have hc : A.components (A.Φ z) (fun y => U y (Y y)) = fun y => L y (Y y) := rfl
    have hd : A.components (A.Φ z) (fun y => U y (Y z)) = fun y => L y (Y z) := rfl
    rw [ambient,ambient,hc,hd,Along.cov,Along.cov,
      fderivWithin_clm_apply (A.unique hz) he hy,
      fderivWithin_clm_apply (A.unique hz) he (differentiableWithinAt_const _)]
    simp only [fderivWithin_const_apply,zero_apply,map_zero,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,add_apply,zero_add]
    abel
  rw [full,ha,map_add]
  congr 1
  exact (chartD_invertible I (mem_extChartAt_source _)).inverse_apply_self _

theorem push_components_diff (hz : z ∈ D) :
    DifferentiableWithinAt ℝ (A.formComponents (A.Φ z) A.push) D z := by
  have hs : ∀ᶠ y in 𝓝[D] z, A.Φ y ∈ (extChartAt I (A.Φ z)).source :=
    (A.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds (I := I) _)
  have he : A.formComponents (A.Φ z) A.push =ᶠ[𝓝[D] z] fderivWithin ℝ (A.patch (A.Φ z)) D := by
    filter_upwards [self_mem_nhdsWithin,hs] with y hy ha
    exact ContinuousLinearMap.ext fun V => (A.patch_deriv hy ha V).symm
  exact (A.along hz).df₂.congr_of_eventuallyEq_of_mem he hz

theorem identify_components_diff (hz : z ∈ D) :
    DifferentiableWithinAt ℝ (A.formComponents (A.Φ z) A.identifyL) D z := by
  have hN := A.restrict_diff A.N_smooth hz
  let P : Base →L[ℝ] Base :=
    (ContinuousLinearMap.inr ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ ℝ X)
  let S := ContinuousLinearMap.smulRightL ℝ Base E (ContinuousLinearMap.fst ℝ ℝ X)
  have he : A.formComponents (A.Φ z) A.identifyL = fun y =>
      S (A.n y • A.components (A.Φ z) (A.restrict (N I g t u)) y) +
        (A.formComponents (A.Φ z) A.push y).comp P := by
    funext y
    refine ContinuousLinearMap.ext fun V => ?_
    change chartD I (A.Φ z) (A.Φ y) ((A.n y * V.1) • N I g t u (A.Φ y) + A.push y (0,V.2)) =
      V.1 • A.n y • chartD I (A.Φ z) (A.Φ y) (N I g t u (A.Φ y)) +
        chartD I (A.Φ z) (A.Φ y) (A.push y (0,V.2))
    rw [map_add,map_smul,smul_smul,mul_comm]
  rw [he]
  exact (S.differentiableAt.comp_differentiableWithinAt z ((A.n_diff hz).smul hN)).add
    ((A.push_components_diff hz).clm_comp (differentiableWithinAt_const _))

/-- The screen part of the derivative of a section along the cylinder. -/
def nablaP (F : A.Section) (z V : Base) : TangentSpace I (A.Φ z) :=
  (A.screen (A.Φ z)).proj (A.full F z V)

theorem nablaP_restrict {F : ∀ p : M, TangentSpace I p} (hF : SmoothField I F) (hz : z ∈ D)
    (V : Base) : A.nablaP (A.restrict F) z V = A.screenDerivative F (A.Φ z) (A.push z V) := by
  rw [nablaP,A.full_restrict hF hz]
  rfl

theorem nablaP_plane (F : A.Section) (z V : Base) :
    A.nablaP F z V ∈ (A.screen (A.Φ z)).plane := (A.screen_valid _).proj_mem _

/-- The slice derivative splits into its screen part and its N component. -/
theorem nablaE_split (hz : z ∈ D) (F : A.Section) (V : Base) :
    A.nablaE F z V = A.nablaP F z V +
      g (A.Φ z) (A.full F z V) (N I g t u (A.Φ z)) • N I g t u (A.Φ z) := by
  have ht : (A.screen (A.Φ z)).flat (A.screen (A.Φ z)).T (A.full F z V) =
      g (A.Φ z) (A.full F z V) (A.T (A.Φ z)) := A.metric.symm _ _ _
  have hn : (A.screen (A.Φ z)).flat (A.screen (A.Φ z)).N (A.full F z V) =
      g (A.Φ z) (A.full F z V) (N I g t u (A.Φ z)) := A.metric.symm _ _ _
  rw [A.nablaE_full hz,nablaP,Screen.proj_apply,ht,hn,project]
  exact (sub_add_cancel _ _).symm

/-- A moving section vector: the ambient derivative of its lift. -/
theorem lift_eval (hz : z ∈ D) {Y : Base → X} (hY : DifferentiableWithinAt ℝ Y D z) (V : Base) :
    A.full (fun y => A.lift y (Y y)) z V =
      A.full (A.pushed (0,Y z)) z V + A.lift z (fderivWithin ℝ Y D z V) := by
  have hy : DifferentiableWithinAt ℝ (fun y => ((0:ℝ),Y y)) D z :=
    (differentiableWithinAt_const _).prodMk hY
  have hd : fderivWithin ℝ (fun y => ((0:ℝ),Y y)) D z V = (0,fderivWithin ℝ Y D z V) :=
    DFunLike.congr_fun (((hasFDerivWithinAt_const (0:ℝ) z D).prodMk
      hY.hasFDerivWithinAt).fderivWithin (A.unique hz)) V
  have h := A.full_eval hz (A.push_components_diff hz) hy V
  rw [hd] at h
  exact h

end Curvature.Optical.Cylinder.Data
