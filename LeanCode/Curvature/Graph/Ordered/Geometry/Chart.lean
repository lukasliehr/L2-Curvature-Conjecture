import Curvature.Graph.Ordered.Geometry.Induced
import Curvature.Graph.Clock.Basic

/-!
# The intrinsic graph metric in a label chart

The time component of the graph differential is the derivative
of the real height. Comparing the spacelike condition in a label
chart therefore uses the label derivative, with the time and
spatial components evaluated at the moving point.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Ordered
open NormalFoliation (Data)
open FirstJets (graphForm graphForm_apply)
local notation "I" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {J : Opens ℝ} {q : Y → J} {y : Y}
    {χ : OpenPartialHomeomorph Y X}

theorem graph_derivative (hf : ContMDiff I R 1 (fun y => (q y).val)) (y : Y)
    (u : TangentSpace I y) :
    mfderiv I A (fun x => (q x,x)) y u = (mvfderiv I (fun x => (q x).val) y u,u) := by
  let j := fun y => (q y,y)
  have hq : ContMDiff I R 1 q := by
    intro x
    have hh : ContMDiffWithinAt I R 1 (Subtype.val ∘ q) univ x ↔ ContMDiffWithinAt I R 1 q univ x :=
      ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
    exact hh.mp (hf x)
  have hj : ContMDiff I A 1 j := by
    rw [modelWithCornersSelf_prod]
    exact hq.prodMk contMDiff_id
  have ht : MDifferentiableAt A R Coarea.ZeroShift.clock (j y) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_subtype_val («I» := R) (n := ∞) (U := J)).mdifferentiable (by simp) _ |>.comp _
      mdifferentiableAt_fst
  have hs : MDifferentiableAt A I Prod.snd (j y) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hd := hj.mdifferentiable one_ne_zero y
  have h₁ := mfderiv_comp_apply y ht hd u
  have h₂ := mfderiv_comp_apply y hs hd u
  have hπ (v : TangentSpace A (j y)) : mfderiv A I Prod.snd (j y) v = (v : ℝ × X).2 := by
    erw [modelWithCornersSelf_prod,mfderiv_snd («I» := R) (I' := I)]
    rfl
  change (mfderiv I A j y u : ℝ × X) = _
  apply Prod.ext
  · exact (Coarea.ZeroShift.clock_deriv (j y) _).symm.trans h₁.symm
  · rw [hπ] at h₂
    exact h₂.symm.trans (DFunLike.congr_fun (mfderiv_id («I» := I) (x := y)) u)

theorem graph_metric (d : Data (E := X) J Y) (hf : ContMDiff I R 1 (fun y => (q y).val))
    (y : Y) (u v : TangentSpace I y) :
    inducedField I A (fun x => (q x,x)) d.metric y u v =
      d.h (q y) y u v - d.n ((q y).val,y)^2 *
        (mvfderiv I (fun x => (q x).val) y u * mvfderiv I (fun x => (q x).val) y v) := by
  rw [inducedField_apply,graph_derivative hf,graph_derivative hf,d.metric_apply]
  dsimp only
  ring

omit [IsManifold I ∞ Y] in
theorem slope_apply {f : Y → ℝ} (hf : ContMDiff I R 1 f)
    (hc : χ ∈ maximalAtlas I ∞ Y) (hy : y ∈ χ.source) (v : TangentSpace I y) :
    fderiv ℝ (f ∘ χ.symm) (χ y) (Atlas.differential hc hy v) = mvfderiv I f y v := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hc (χ.map_source hy)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp (χ y) (hf.mdifferentiable one_ne_zero _) hd
  rw [mfderiv_eq_fderiv,χ.left_inv hy] at he
  rw [he]
  change mvfderiv I f y ((Atlas.differential hc hy).symm (Atlas.differential hc hy v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem graph_metric_chart (d : Data (E := X) J Y)
    (hf : ContMDiff I R 1 (fun y => (q y).val))
    (hc : χ ∈ maximalAtlas I ∞ Y) (hy : y ∈ χ.source) (u v : TangentSpace I y) :
    let z := ((q y).val,χ y)
    let p := fderiv ℝ ((fun x => (q x).val) ∘ χ.symm) (χ y)
    inducedField I A (fun x => (q x,x)) d.metric y u v =
      graphForm (d.spatialIn χ z) (d.lapseIn χ z) p
        (Atlas.differential hc hy u) (Atlas.differential hc hy v) := by
  dsimp only [Data.spatialIn,Data.lapseIn]
  rw [graph_metric d hf,graphForm_apply,Atlas.coefficients_apply hc hy,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    χ.left_inv hy,slope_apply hf hc hy,slope_apply hf hc hy]

end Curvature.Graph.Ordered
