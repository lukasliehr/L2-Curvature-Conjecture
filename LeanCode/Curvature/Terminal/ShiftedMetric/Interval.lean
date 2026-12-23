import Curvature.WaveAtlas.IntervalProduct
import Curvature.Optical.NormalizedPhase.AngleInverse

/-!
# Real time on a clock interval and its translation

For `st:fd203-1:shifted-metric`. A nondegenerate interval is a manifold
with its included ends as boundary, in the charts of
`st:fm203-1:interval-product`. The inclusion into the line is smooth with
invertible differential, also at an included end. Translation is a
diffeomorphism of the two intervals and preserves the real time tangent.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.ShiftedMetric

open Time (halfModel)
attribute [local instance] Time.Domain.charts Time.Domain.manifold
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {J : Time.Domain}

theorem out_chart {a s : J} (hs : s ∈ (extChartAt halfModel a).source) :
    (J.preferred a).out (extChartAt halfModel a s) = s.val := by
  rw [J.coordinate a s hs,(J.preferred a).out_into]

private theorem val_eventually (s : J) :
    (Subtype.val : J → ℝ) =ᶠ[𝓝 s] (J.preferred s).out ∘ extChartAt halfModel s := by
  filter_upwards [extChartAt_source_mem_nhds (I := halfModel) s] with z hz
  exact (out_chart hz).symm

theorem val_smooth : ContMDiff halfModel R₁ ∞ (Subtype.val : J → ℝ) := fun s =>
  (((J.preferred s).out_smooth.contMDiff.contMDiffAt).comp s
    (contMDiffAt_extChartAt (I := halfModel))).congr_of_eventuallyEq (val_eventually s)

/-- The differential of real time on the interval. -/
def dv (s : J) : TangentSpace halfModel s →L[ℝ] ℝ := mfderiv halfModel R₁ (Subtype.val : J → ℝ) s

theorem dv_invertible (s : J) : (dv s).IsInvertible := by
  have ho : MDifferentiableAt R₁ R₁ (J.preferred s).out (extChartAt halfModel s s) :=
    ((J.preferred s).out_smooth.differentiable (by simp) _).mdifferentiableAt
  have hc : MDifferentiableAt halfModel R₁ (extChartAt halfModel s) s :=
    mdifferentiableAt_extChartAt (mem_chart_source _ s)
  have h : dv s = (fderiv ℝ (J.preferred s).out (extChartAt halfModel s s)).comp
      (chartD halfModel s s) := by
    have h := mfderiv_comp s ho hc
    rw [mfderiv_eq_fderiv] at h
    exact ((val_eventually s).mfderiv_eq (I := halfModel) (I' := R₁)).trans h
  rw [h]
  exact (Optical.NormalizedPhase.fderiv_invertible
    ((J.preferred s).out_smooth.differentiable (by simp))
    ((J.preferred s).into_smooth.differentiable (by simp)) (J.preferred s).into_out
    (J.preferred s).out_into _).comp (chartD_invertible halfModel (mem_extChartAt_source s))

/-- The real time tangent, also at an included end. -/
def timeVector (s : J) : TangentSpace halfModel s := (dv s).inverse 1

@[simp] theorem dv_timeVector (s : J) : dv s (timeVector s) = 1 :=
  (dv_invertible s).self_apply_inverse 1

/-- A map into the interval is smooth when its real value is. -/
theorem smooth_into {E H L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace L] [ChartedSpace H L] {I : ModelWithCorners ℝ E H}
    {f : L → J} (hf : ContMDiff I R₁ ∞ fun x => (f x).val) : ContMDiff I halfModel ∞ f := by
  have hc : Continuous f := Topology.IsEmbedding.subtypeVal.continuous_iff.mpr hf.continuous
  intro x
  refine contMDiffAt_iff_target.mpr ⟨hc.continuousAt,?_⟩
  refine (((J.preferred (f x)).into_smooth.contMDiff.contMDiffAt).comp x (hf x)
    ).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := halfModel) (f x))] with y hy
  exact J.coordinate (f x) (f y) hy

/-- The interval `a + J`. -/
def translate (J : Time.Domain) (a : ℝ) : Time.Domain where
  carrier := (fun v => v - a) ⁻¹' J.carrier
  connected := J.connected.preimage_mono fun _ _ h => sub_le_sub_right h a
  proper := by
    obtain ⟨s,hs,r,hr,h⟩ := J.proper
    exact ⟨a+s,by simpa using hs,a+r,by simpa using hr,by linarith⟩

theorem translate_carrier (J : Time.Domain) (a : ℝ) :
    (translate J a).carrier = (fun s => a + s) '' J.carrier := by
  ext v
  refine ⟨fun h => ⟨v-a,h,by ring⟩,?_⟩
  rintro ⟨s,hs,rfl⟩
  exact show a + s - a ∈ J.carrier by simpa using hs

/-- Translation of the clock interval. -/
def shift (J : Time.Domain) (a : ℝ) : translate J a ≃ₘ^∞⟮halfModel,halfModel⟯ J where
  toFun v := ⟨v.val - a,v.property⟩
  invFun s := ⟨s.val + a,show s.val + a - a ∈ J.carrier by simp⟩
  left_inv v := Subtype.ext (sub_add_cancel v.val a)
  right_inv s := Subtype.ext (add_sub_cancel_right s.val a)
  contMDiff_toFun := smooth_into (val_smooth.sub contMDiff_const)
  contMDiff_invFun := smooth_into (val_smooth.add contMDiff_const)

@[simp] theorem shift_val (a : ℝ) (v : translate J a) : (shift J a v).val = v.val - a := rfl

/-- Translation preserves the differential of real time. -/
theorem dv_shift (a : ℝ) (v : translate J a) (c : TangentSpace halfModel v) :
    dv (shift J a v) (mfderiv halfModel halfModel (shift J a) v c) = dv v c := by
  have h₁ := (val_smooth (J := J)).mdifferentiable (by simp) (shift J a v)
  have h₂ := (shift J a).contMDiff.mdifferentiable (by simp) v
  have h₃ := (val_smooth (J := translate J a)).mdifferentiable (by simp) v
  have h : HasMFDerivAt halfModel R₁ (fun v : translate J a => v.val - a) v (dv v) :=
    (h₃.hasMFDerivAt.sub (hasMFDerivAt_const a v)).congr_mfderiv (sub_zero _)
  exact DFunLike.congr_fun ((mfderiv_comp v h₁ h₂).symm.trans h.mfderiv) c

end Curvature.Terminal.ShiftedMetric
