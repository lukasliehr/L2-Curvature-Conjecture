import Curvature.Showcase.Interface
import Curvature.ClassicalLapse.NormalData.Datum
import Curvature.Registration.IntegratedLapse

/-!
# The label fields of a smooth development

A smooth development of a labelled datum over the closed interval `[0,T]` has a lapse, metrics and
second forms on the labels. They are extended to all real times by the nearest time of the interval,
and `represents` says that they represent the development. The other theorems are conditions of the
showcase on such fields: the trace condition, the initial values and the limit of the lapse at
infinity.
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Result

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {D : MaximalData.{u}} (𝒟 : SmoothDevelopment.{u,v,w,z} D) {T : ℝ}

section Definition

variable (hT : 0 < T) (hJ : 𝒟.J.carrier = Icc 0 T)

/-- The time of the interval `[0,T]` that is nearest to the real number `s`. -/
def time (s : ℝ) : 𝒟.J := ⟨projIcc 0 T hT.le s, hJ.ge (projIcc 0 T hT.le s).2⟩

theorem time_val {s : ℝ} (hs : s ∈ Icc 0 T) : (time 𝒟 hT hJ s).val = s :=
  congrArg Subtype.val (projIcc_of_mem hT.le hs)

/-- The lapse in the labels. -/
def lapse (s : ℝ) : D.M → ℝ := 𝒟.dev.labelLapse (time 𝒟 hT hJ s).val

/-- The metrics of the slices in the labels. -/
def metric (s : ℝ) : Metric D.M :=
  (𝒟.dev.product.riemannian 𝒟.dev.space (time 𝒟 hT hJ s)).bundleMetric

/-- The second forms of the slices in the labels. -/
def second (s : ℝ) : Tensor2 D.M := 𝒟.dev.product.second 𝒟.dev.space (time 𝒟 hT hJ s).val

theorem represents : Represents (S := D.M) 𝒟.dev.space 𝒟.dev.product T (lapse 𝒟 hT hJ)
    (metric 𝒟 hT hJ) (second 𝒟 hT hJ) where
  carrier := hJ
  lapse s hs x := by
    rw [lapse, time_val 𝒟 hT hJ hs]
    rfl
  metric s hs := by
    rw [metric, IsRiemannian.bundleMetric_inner, time_val 𝒟 hT hJ hs]
  second s hs := by
    rw [second, time_val 𝒟 hT hJ hs]

end Definition

section Conditions

variable {𝒟} {n : ℝ → D.M → ℝ} {γ : ℝ → Metric D.M} {κ : ℝ → Tensor2 D.M}
    (R : Represents (S := D.M) 𝒟.dev.space 𝒟.dev.product T n γ κ)

include R

theorem trace_zero {s : ℝ} (hs : s ∈ Icc 0 T) (h : IsRiemannian 𝓘₃ (γ s).inner) (x : D.M) :
    Initial.trace h (κ s) x = 0 := by
  have H := 𝒟.dev.mean_zero ⟨s, R.carrier.ge hs⟩ x
  have e := R.metric s hs
  rw [← R.second s hs]
  revert h
  rw [← e]
  exact fun _ => H

theorem initial_metric (hT : 0 < T) : (γ 0).inner = D.g :=
  (R.metric 0 ⟨le_rfl, hT.le⟩).symm.trans 𝒟.dev.initial_metric

theorem initial_second (hT : 0 < T) : κ 0 = D.k :=
  (R.second 0 ⟨le_rfl, hT.le⟩).symm.trans 𝒟.dev.initial_second

theorem lapse_tendsto {s : ℝ} (hs : s ∈ Icc 0 T) : Tendsto (n s) (cocompact D.M) (𝓝 1) :=
  (𝒟.dev.rate_cocompact (R.carrier.ge hs)).congr fun x => R.lapse s hs x

end Conditions

end Curvature.Showcase.Result
