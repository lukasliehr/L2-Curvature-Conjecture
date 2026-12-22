import Mathlib.Analysis.RCLike.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Real and complex functions on a real manifold

Directional derivatives of smooth functions with real or complex values, used
for `st:fm135-1:regularized-norm`. Sums and products are differentiated over
the real numbers, so the same rules apply to both scalar fields.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.AngularCutoff.Metric

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → 𝕜} {p : M}

/-- A smooth function near `p` with real or complex values. -/
abbrev Regular (I : ModelWithCorners ℝ E H) (f : M → 𝕜) (p : M) : Prop :=
  ContMDiffAt I 𝓘(ℝ, 𝕜) ∞ f p

/-- The derivative of a function in one direction. -/
abbrev rate (I : ModelWithCorners ℝ E H) (f : M → 𝕜) (p : M) (v : TangentSpace I p) : 𝕜 :=
  mvfderiv I f p v

theorem Regular.differentiable (hf : Regular I f p) : MDifferentiableAt I 𝓘(ℝ, 𝕜) f p :=
  hf.mdifferentiableAt (by simp)

theorem rate_congr (h : ∀ᶠ x in 𝓝 p, f x = g x) (v : TangentSpace I p) :
    rate I f p v = rate I g p v := by
  have hh : f =ᶠ[𝓝 p] g := h
  exact DFunLike.congr_fun (hh.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, 𝕜))) v

theorem Regular.mul (hf : Regular I f p) (hg : Regular I g p) :
    Regular I (fun x => f x * g x) p :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := 𝕜)).contDiffAt.comp_contMDiffAt (hf.prodMk_space hg)

theorem rate_add (hf : Regular I f p) (hg : Regular I g p) (v : TangentSpace I p) :
    rate I (fun x => f x + g x) p v = rate I f p v + rate I g p v :=
  DFunLike.congr_fun (mvfderiv_fun_add hf.differentiable hg.differentiable) v

theorem rate_mul (hf : Regular I f p) (hg : Regular I g p) (v : TangentSpace I p) :
    rate I (fun x => f x * g x) p v = rate I f p v * g p + f p * rate I g p v := by
  have h := (hf.differentiable.hasMFDerivAt.mul' hg.differentiable.hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun h v).trans (add_comm _ _)

theorem rate_sum {ι : Type*} (s : Finset ι) {F : ι → M → 𝕜} (hF : ∀ i, Regular I (F i) p)
    (v : TangentSpace I p) :
    Regular I (fun x => ∑ i ∈ s, F i x) p ∧
      rate I (fun x => ∑ i ∈ s, F i x) p v = ∑ i ∈ s, rate I (F i) p v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contMDiffAt_const, DFunLike.congr_fun (mvfderiv_const (I := I) (0 : 𝕜)) v⟩
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(hF i).add ih.1, by rw [rate_add (hF i) ih.1, ih.2]⟩

end Curvature.AngularCutoff.Metric
