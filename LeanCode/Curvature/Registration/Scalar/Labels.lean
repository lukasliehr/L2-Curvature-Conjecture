import Curvature.Registration.Scalar.Glue

/-!
# The scalar solution in the physical manifold

Local representatives on every label chart imply ambient smoothness.
Recover the intrinsic time equation on every closed subsegment with
the appropriate within derivative, and the full differential on the
terminal slice.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)] [∀ s : J, IsManifold S ∞ (Temporal.Leaf J t s)]
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)

open Temporal (Leaf inclusion)
local notation "D" => 𝓘(ℝ,Target)

variable {Y₀ Y₁ : N → Target}
    (he : ∀ χ ∈ maximalAtlas S ∞ N,
      Evolution I g J t F T Y₀ Y₁ A B χ (components I g t F χ Y L))

include hs he

theorem physical_smooth :
    ContMDiff I D ∞ Y ∧ HasChartExtensions I D Y ∧ SmoothLinear I L :=
  smooth_of_components h hs (fun χ hχ => (he χ hχ).extendsAt)

theorem physical_line (x : N) {U : Set ℝ} (hU : U ⊆ J.carrier) (hr : s ∈ U)
    (hu : UniqueDiffWithinAt ℝ U s) :
    LineAt h.space.slab.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => Y (F (r,x))) (fun r => L (F (r,x))) A B U s := by
  let c := chartAt X x
  have hc : c ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source X x
  let z := fun r => (Y (F (r,x)),(L (F (r,x))).comp (frame I g t F c r x))
  have hd : HasDerivWithinAt z
      (rhs (chartLapse I g t F c) (connection I g F J t c) A B (s,c x) (z s)) U s := by
    have H := ((he c hc).equation _ (c.map_source hx) _ (hU hr)).mono hU
    simp only [components_apply hx] at H
    exact H
  have hv : velocity (chartLapse I g t F c) A (s,c x) (z s) =
      lapse I g t (F (s,x)) • A (L (F (s,x)) (normal I g t (F (s,x)))) := by
    simp only [velocity,chartLapse,c.left_inv hx,z,ContinuousLinearMap.comp_apply,frame_time,
      normalVelocity,map_smul,inv_smul_smul₀ (lapse_pos (hs.1.timelike _)).ne']
  unfold LineAt
  dsimp only
  rw [← hv]
  refine ⟨first_derivative hd,?_⟩
  intro W hW
  have hw := inverse_differentiable hs.1 hc hx hU hr (mem_extChartAt_source _)
    ((hW _ (mem_extChartAt_source _)).differentiableWithinAt (by simp))
  have hh := along_vector hd hw.hasDerivWithinAt
  have hw' (r) (hm : r ∈ U) :
      (z r).2 ((frame I g t F c r x).inverse (W r)) = L (F (r,x)) (W r) := by
    exact congrArg (L (F (r,x))) ((frame_invertible hs.1 hc (hU hm) hx).self_apply_inverse _)
  rw [hw' s hr] at hh
  rw [inverse_alongD hs.1 hc hx hU hr hu hw.hasDerivWithinAt]
  exact hh.congr_of_mem (fun r hm => (hw' r hm).symm) hr

theorem physical_top (x : N) :
    Y (F (T,x)) = Y₀ x ∧
    L (F (T,x)) (normal I g t (F (T,x))) = Y₁ x ∧
    L (F (T,x)) = mvfderiv I Y (F (T,x)) := by
  let c := chartAt X x
  have hc : c ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source X x
  have ht : T ∈ J.carrier := h.interval.symm ▸ right_mem_Icc.mpr h.lt.le
  have H := (he c hc).trace _ (c.map_source hx)
  rw [components_apply hx] at H
  have hh := congrArg (fun z : State => z.2 (1,0)) H
  change L (F (T,x)) (frame I g t F c T x (1,0)) = _ at hh
  rw [frame_time,normalVelocity,map_smul,terminal_time,Function.comp_apply,c.left_inv hx,
    chartLapse,c.left_inv hx] at hh
  refine ⟨?_,(smul_right_injective _ (lapse_pos (hs.1.timelike _)).ne') hh,?_⟩
  · exact (congrArg Prod.fst H).trans (congrArg Y₀ (c.left_inv hx))
  · exact linear_eq_deriv hs.1 (physical_smooth h hs he).2.1 hc ht hx
      ((he c hc).differential _ (c.map_source hx))

end Curvature.Registration.Scalar
