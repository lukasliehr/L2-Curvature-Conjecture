import Curvature.Connection.Setting.Level
import Curvature.Connection.Temporal.ProductChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The leaves of a product chart

For `st:fd040-2:normal-product` and `st:fd040-2:chart-operator`. If `Ω` contains `{s} × ℝ³`, the
map `x ↦ (s,x)` in the product coordinates is a smooth embedding whose image is the level `t = s`.
Its smoothness follows from the inverse function theorem for a local extension of the coordinates.
The induced metric is `h(s,·)`.
-/

open Filter Module Set Manifold IsManifold Topology
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Connection.Temporal.ProductChart

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω) {s : ℝ}
  (hs : ∀ x : X, (s,x) ∈ Ω)

/-- The leaf `x ↦ (s,x)`. -/
def slice (x : X) : M := (P.exists_point (hs x)).choose

@[simp] theorem map_slice (x : X) : P.map (P.slice hs x) = (s,x) :=
  (P.exists_point (hs x)).choose_spec

theorem map_comp_slice : P.map ∘ P.slice hs = fun x => (s,x) := funext (P.map_slice hs)

theorem slice_embedding : IsEmbedding (P.slice hs) := by
  have h : IsEmbedding (P.map ∘ P.slice hs) := by
    rw [P.map_comp_slice hs]
    exact isEmbedding_prodMkRight s
  exact .of_comp (P.embedding.continuous_iff.mpr h.continuous) P.embedding.continuous h

theorem slice_smooth : ContMDiff 𝓘(ℝ,X) I ∞ (P.slice hs) := by
  letI := FiniteDimensional.complete ℝ E
  intro x
  let p := P.slice hs x
  have hc := (P.slice_embedding hs).continuous.continuousAt (x := x)
  obtain ⟨φ,U,hU,hm,hφ,hx,L,hL⟩ := P.chart_extension p p (mem_extChartAt_source p)
  have ha : ContDiffAt ℝ ∞ φ (extChartAt I p p) := hφ.contDiffAt (hU.mem_nhds hm)
  have hd : HasFDerivAt φ (L : E →L[ℝ] Event) (extChartAt I p p) :=
    hL ▸ (ha.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi := ha.to_localInverse hd hn
  rw [(hx p (mem_extChartAt_source p) hm).1,P.map_slice hs] at hi
  refine contMDiffAt_iff_target.mpr ⟨hc,contMDiffAt_iff_contDiffAt.mpr ?_⟩
  refine (hi.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq ?_
  have ht : Tendsto (extChartAt I p ∘ P.slice hs) (𝓝 x) (𝓝 (extChartAt I p p)) :=
    (continuousAt_extChartAt (I := I) p).tendsto.comp hc
  filter_upwards [hc (extChartAt_source_mem_nhds (I := I) p),ht (hU.mem_nhds hm),
    ht (ha.hasStrictFDerivAt' hd hn).eventually_left_inverse] with y h₁ h₂ h₃
  have h₄ := (hx (P.slice hs y) h₁ h₂).1
  rw [P.map_slice hs] at h₄
  exact h₃.symm.trans (congrArg _ h₄)

theorem slice_deriv (x v : X) :
    P.dι (P.slice hs x) (mfderiv 𝓘(ℝ,X) I (P.slice hs) x v) = ((0:ℝ),v) := by
  have h := mfderiv_comp_apply x (P.etale.mdiff (P.slice hs x))
    ((P.slice_smooth hs).mdifferentiable (by simp) x) v
  rw [P.map_comp_slice hs] at h
  refine h.symm.trans ?_
  have hd : HasFDerivAt (fun y : X => (s,y)) (ContinuousLinearMap.inr ℝ ℝ X) x :=
    hasFDerivAt_prodMk_right s x
  exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans hd.fderiv) v

/-- The leaf is the level `t = s` of the clock. -/
theorem slice_level : Level I 𝓘(ℝ,X) t s (P.slice hs) := by
  refine ⟨chartExtensions_of_smooth contMDiff_id,P.slice_embedding hs,P.slice_smooth hs,
    chartExtensions_of_smooth (P.slice_smooth hs),fun x v w h => ?_,?_⟩
  · have h' := congrArg (P.dι (P.slice hs x)) h
    rw [P.slice_deriv hs,P.slice_deriv hs] at h'
    exact congrArg Prod.snd h'
  · ext p
    refine ⟨?_,fun hp => ⟨(P.map p).2,P.embedding.injective ?_⟩⟩
    · rintro ⟨x,rfl⟩
      exact (P.clock _).symm.trans (congrArg Prod.fst (P.map_slice hs x))
    · rw [P.map_slice hs]
      exact Prod.ext (hp.symm.trans (P.clock p).symm) rfl

/-- The induced metric. -/
theorem slice_metric : inducedField 𝓘(ℝ,X) I (P.slice hs) g = fun x => P.h (s,x) := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [inducedField_apply,P.pair,P.slice_deriv hs,P.slice_deriv hs,P.form_apply,P.map_slice hs]
  simp only [mul_zero,zero_add]
  rfl

include hs in
theorem leaf_riemannian : IsRiemannian 𝓘(ℝ,X) (fun x : X => P.h (s,x) : BilinearField 𝓘(ℝ,X) X) :=
  P.slice_metric hs ▸ C.spatial (P.slice_level hs)

end Curvature.Connection.Temporal.ProductChart
