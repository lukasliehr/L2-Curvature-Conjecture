import Curvature.Geometry.MetricTransport.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Acceleration under a chart pullback

The connection transformation formula cancels the second derivative of
the change of variables. At an endpoint, the geodesic equation in an
ambient germ follows by continuity from the interior. Two extensions
agreeing on the given side have equal velocity and acceleration there.

See `st:fd029-1:transport`.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → Form E} {H : F → Form F} {c : ℝ → E} {s : ℝ}
    {f : E → F} {S U : Set E} {V : Set F}

def acceleration (G : E → Form E) (c : ℝ → E) (s : ℝ) : E :=
  deriv (deriv c) s + christoffel G (c s) (deriv c s) (deriv c s)

theorem acceleration_congr {d : ℝ → E} (he : c =ᶠ[𝓝 s] d) :
    acceleration G c s = acceleration G d s := by
  rw [acceleration,acceleration,he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds]

theorem acceleration_continuous [FiniteDimensional ℝ E] (hG : IsMetricOn G U) (hu : c s ∈ U)
    (hc : ContDiffAt ℝ 2 c s) : ContinuousAt (acceleration G c) s := by
  letI := FiniteDimensional.complete ℝ E
  have hd : ContDiffAt ℝ 1 (deriv c) s := hc.derivWithin (by norm_num)
  have he : ContDiffAt ℝ 0 (deriv (deriv c)) s := hd.derivWithin (by norm_num)
  have hΓ := hG.smooth_christoffel.continuousOn.continuousAt (hG.isOpen.mem_nhds hu)
  exact he.continuousAt.add (((hΓ.comp hc.continuousAt).clm_apply hd.continuousAt).clm_apply
    hd.continuousAt)

theorem acceleration_limit [FiniteDimensional ℝ E] (hG : IsMetricOn G U) (hu : c s ∈ U)
    (hc : ContDiffAt ℝ 2 c s) {A : Set ℝ} (hs : s ∈ closure A)
    (hzero : ∀ᶠ t in 𝓝[A] s, acceleration G c t = 0) : acceleration G c s = 0 := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hs
  exact tendsto_nhds_unique_of_eventuallyEq
    ((acceleration_continuous hG hu hc).continuousWithinAt (s := A))
    tendsto_const_nhds hzero

/-- Independence of the ambient extension of the curve at a regular face. -/
theorem acceleration_germ {d : ℝ → E} {A : Set ℝ} (hs : s ∈ closure (interior A))
    (hc : ContDiffAt ℝ 2 c s) (hd : ContDiffAt ℝ 2 d s)
    (he : c =ᶠ[𝓝[A] s] d) (hG : IsMetricOn G U) (hu : c s ∈ U)
    [FiniteDimensional ℝ E] : acceleration G c s = acceleration G d s := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hs
  have he' := he.filter_mono (nhdsWithin_mono s interior_subset)
  have hc' : c s = d s := tendsto_nhds_unique_of_eventuallyEq hc.continuousAt.continuousWithinAt
    hd.continuousAt.continuousWithinAt he'
  have hu' : d s ∈ U := hc' ▸ hu
  apply tendsto_nhds_unique_of_eventuallyEq
    ((acceleration_continuous hG hu hc).continuousWithinAt (s := interior A))
    ((acceleration_continuous hG hu' hd).continuousWithinAt (s := interior A))
  have H := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds H] with t ht ht'
  apply acceleration_congr
  filter_upwards [mem_interior_iff_mem_nhds.mp ht,ht'] with r hr hhr
  exact hhr hr

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (P : MetricPullbackOn f G H S U V)
include P

/-- A vector along the curve need not be the restriction of any ambient field. -/
theorem MetricPullbackOn.along_curve (hx : c s ∈ S) (hc : DifferentiableAt ℝ c s)
    {Y : ℝ → E} (hY : DifferentiableAt ℝ Y s) :
    fderiv ℝ f (c s) (deriv Y s + christoffel G (c s) (deriv c s) (Y s)) =
      deriv (fun t => fderiv ℝ f (c t) (Y t)) s +
        christoffel H (f (c s)) (deriv (f ∘ c) s) (fderiv ℝ f (c s) (Y s)) := by
  have hdf := ((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hddf := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have hv := (hddf.comp_hasDerivAt s hc.hasDerivAt).clm_apply hY.hasDerivAt
  simp only [Function.comp_def] at hv
  rw [map_add,P.christoffel_map hx,hv.deriv,(hdf.comp_hasDerivAt s hc.hasDerivAt).deriv]
  abel

theorem MetricPullbackOn.acceleration_map (hx : c s ∈ S) (hc : ContDiffAt ℝ 2 c s) :
    fderiv ℝ f (c s) (acceleration G c s) = acceleration H (f ∘ c) s := by
  have hd : ContDiffAt ℝ 1 (deriv c) s := hc.derivWithin (by norm_num)
  have he : deriv (f ∘ c) =ᶠ[𝓝 s] fun t => fderiv ℝ f (c t) (deriv c t) := by
    filter_upwards [hc.eventually (by simp),hc.continuousAt.preimage_mem_nhds
      (P.source.isOpen.mem_nhds (P.subset hx))] with t ht hu
    exact ((((P.smooth.contDiffAt (P.source.isOpen.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [acceleration,acceleration,P.along_curve hx (hc.differentiableAt (by norm_num))
    (hd.differentiableAt one_ne_zero),he.deriv_eq,he.eq_of_nhds]
  rfl

end Curvature.Chart
