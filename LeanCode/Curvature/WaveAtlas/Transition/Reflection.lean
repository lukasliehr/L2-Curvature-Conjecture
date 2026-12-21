import Curvature.WaveAtlas.Transition.Transport

/-!
# Reflection of zero-shift metrics

For `st:a15-collar:transition` the pointwise reflection matrix
preserves the block form. Precomposition of the matrix field with
time reversal therefore gives the actual pullback. This transports
the vacuum equation and harmonic time on precisely the original slab.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


variable {T d C : ℝ} {U : Set (Domain 3)} {g h : Field} {O : Set X} {x : X}

def reflection : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X -
    (2:ℝ) • (EuclideanSpace.proj (0 : Fin 4) : X →L[ℝ] ℝ).smulRight (axis 0)

theorem reflection_apply (x : X) : reflection x = x - (2 * x 0) • axis 0 := by
  change x - (2:ℝ) • (x 0 • axis 0) = _
  rw [smul_smul]

theorem reflection_time (x : X) : reflection x 0 = -(x 0) := by
  rw [reflection_apply,PiLp.sub_apply,PiLp.smul_apply,axis_time,smul_eq_mul]
  ring

theorem reflection_space (x : X) : spacePart (reflection x) = spacePart x := by
  ext i
  simp [spacePart,reflection_apply,axis]

theorem reflection_point (t : ℝ) (y : Domain 3) : reflection (point t y) = point (-t) y := by
  conv_lhs => rw [← point_spacePart (reflection _)]
  rw [reflection_time,reflection_space,spacePart_point,point_time]

theorem reflection_slab (T : ℝ) (U : Set (Domain 3)) : MapsTo reflection (Ω T U) (Ω T U) := by
  intro z hz
  change z 0 ∈ Ioo (-T) T ∧ spacePart z ∈ U at hz
  change reflection z 0 ∈ Ioo (-T) T ∧ spacePart (reflection z) ∈ U
  rw [reflection_time,reflection_space]
  exact ⟨⟨neg_lt_neg hz.1.2,neg_lt.mpr hz.1.1⟩,hz.2⟩

theorem reflection_cap (hx : x ∈ cap 0 d) : reflection x = x := by
  rw [reflection_apply,hx.1,mul_zero,zero_smul,sub_zero]

theorem NormalMetric.time_pair (hg : NormalMetric O g) (hx : x ∈ O) (v : X) :
    metric g x (axis 0) v = v 0 * (g x).val 0 0 := by
  have he := hg.shift x hx (v - v 0 • axis 0) (by simp [axis_time])
  rw [map_sub,map_smul,smul_eq_mul,metric_axis] at he
  exact sub_eq_zero.mp he

theorem NormalMetric.reflect_pair (hg : NormalMetric O g) (hx : x ∈ O) (u v : X) :
    metric g x (reflection u) (reflection v) = metric g x u v := by
  have hv : metric g x u (axis 0) = u 0 * (g x).val 0 0 :=
    (RicciCoordinates.form_symm (Einstein.symm (g x)) u _).trans (hg.time_pair hx u)
  rw [reflection_apply u,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    hg.time_pair hx,reflection_time,reflection_apply v,map_sub,map_smul,smul_eq_mul,hv]
  ring

theorem NormalMetric.reflect (hg : NormalMetric (Ω T U) g) (ho : IsOpen U) :
    NormalMetric (Ω T U) (g ∘ reflection) := by
  have hm := reflection_slab T U
  have h₁ := hg.smooth.comp reflection.contDiff.contDiffOn hm
  have h₂ := hg.units.comp hm
  have hu := slab_open T ho
  have P : Chart.MetricPullbackOn reflection (metric (g ∘ reflection)) (metric g)
      (Ω T U) (Ω T U) (Ω T U) := by
    refine ⟨isMetricOn hu h₁ h₂,isMetricOn hu hg.smooth hg.units,
      reflection.contDiff.contDiffOn,hu.uniqueDiffOn,Subset.rfl,hm,rfl,fun x hx u v => ?_⟩
    rw [reflection.fderiv]
    exact (hg.reflect_pair (hm hx) u v).symm
  refine ⟨h₁,h₂,?_,clock_pullback P h₁ h₂ hg.smooth hg.units
      (show (-1:ℝ) ≠ 0 by norm_num) (fun x _ => by rw [reflection_time,neg_one_mul]) hg.clock,
    fun _ hx => hg.time _ (hm hx),fun _ hx => hg.space _ (hm hx),
    fun _ hx => hg.shift _ (hm hx)⟩
  intro x hx
  ext u v
  rw [P.ricci_map hx,hg.vacuum _ (hm hx)]
  rfl

theorem Speed.reflect (hs : Speed (Ω T U) g C) : Speed (Ω T U) (g ∘ reflection) C :=
  fun _ hx v hv => hs _ (reflection_slab T U hx) v hv

theorem reflect_jet (ho : IsOpen U) (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hj : EqOn (jet g) (jet h) (cap 0 d)) (hcap : cap 0 d ⊆ Ω T U) :
    EqOn (jet (g ∘ reflection)) (jet (h ∘ reflection)) (cap 0 d) := by
  intro x hx
  have hn := (slab_open _ ho).mem_nhds (reflection_slab T U (hcap hx))
  have hd : fderiv ℝ g x = fderiv ℝ h x := Gauge.axis_ext (congrFun (hj hx))
  funext i
  rw [jet,jet,fderiv_comp _ ((hg.smooth.contDiffAt hn).differentiableAt (by simp))
    reflection.differentiableAt,fderiv_comp _ ((hh.smooth.contDiffAt hn).differentiableAt (by simp))
      reflection.differentiableAt,reflection_cap hx,hd]

end Curvature.WaveAtlas.Transition
