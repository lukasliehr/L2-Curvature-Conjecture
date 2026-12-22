import Curvature.Initial.RowProjection.Differential
import Curvature.Initial.RowFields.Scalar
import Curvature.Initial.NormalLapseEstimate.Ambient

/-!
# Continuous representatives of the projected rows

Use the actual tangent Hessian entries as continuous majorants
before applying the directional seminorm. This keeps measurability
of the individual factors separate from their norm estimates.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)
local notation "M" => P.G.metric
local notation "Γ" => symbolLength P.G.g
variable (q : Probe P) (w : Sphere) (f : Space → ℝ)
local notation "p" => P.G.phase w
local notation "N" => P.G.N w
local notation "T" => P.G.nablaNLength w
local notation "B" => P.G.gradLength f

theorem data (P : Pair) : Local.SmoothData P.G.g P.G.g :=
  ⟨P.metric_smooth,P.metric_smooth,P.G.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (P.G.positive x).isHermitian⟩

theorem connection_continuous : Continuous Γ := by
  have ht := (data P).patch
  have hc := (contDiffOn_univ.mp ht.chart.smooth_christoffel).continuous
  refine Continuous.norm (f := symbols P.G.g) ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have he (x : Space) : symbols P.G.g x i =
      P.G.metric.Γ x (axis i.2.1) (axis i.2.2) i.1 :=
    RicciCoordinates.Γ_chart ht.metric₂ P.metric_smooth.contDiffOn
      (mem_univ x) i.1 i.2.1 i.2.2
  change Continuous (fun x => symbols P.G.g x i)
  simp_rw [he]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).continuous.comp
    ((hc.clm_apply continuous_const).clm_apply continuous_const)

theorem normal_continuous : Continuous T := by
  have hf := NormalLapseEstimate.frame_continuous (data P)
  have hc := (contDiffOn_univ.mp (data P).patch.chart.smooth_christoffel).continuous
  have hn := contDiffOn_univ.mp (p).normal_regular
  have hg := (contDiffOn_univ.mp P.G.metric.dot_regular).continuous
  have hh (i : Fin 3) : Continuous (fun x => P.G.metric.nabla N x (Continuity.frame (P.G.g x) i)) :=
    ((hn.continuous_fderiv (by norm_num)).clm_apply (hf i)).add
      ((hc.clm_apply (hf i)).clm_apply hn.continuous)
  exact (continuous_finsetSum _ fun i _ =>
    (((hg.clm_apply (hh i)).clm_apply (hh i)).sqrt).pow 2).sqrt

theorem project_smooth :
    ContDiff ℝ (∞:ℕ∞ω) (fun x => (p).project x (q.Y x)) := by
  have hg : ContDiff ℝ (∞:ℕ∞ω) P.G.metric.dot :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular P.metric_smooth.contDiffOn)
  have hn : ContDiff ℝ (∞:ℕ∞ω) N := SelectedCartesian.normal_smooth (RowFields.regular P) w
  exact q.smooth.sub (((hg.clm_apply hn).clm_apply q.smooth).smul hn)

theorem project_joint :
    ContMDiff J 𝓘(ℝ,Space) ∞
      (fun z : Space × Sphere => (P.G.phase z.2).project z.1 (q.Y z.1)) := by
  have hg : ContDiff ℝ (∞:ℕ∞ω) P.G.metric.dot :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular P.metric_smooth.contDiffOn)
  have hn := RowRegular.normal_smooth P
  have hq : ContMDiff J 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => q.Y z.1) :=
    q.smooth.contMDiff.comp contMDiff_fst
  exact hq.sub ((((hg.contMDiff.comp contMDiff_fst).clm_apply hn).clm_apply hq).smul hn)

variable (hf : ContDiff ℝ (∞:ℕ∞ω) f)
include hf

theorem component_smooth : ContDiff ℝ (∞:ℕ∞ω) (component P q w f) :=
  (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply (project_smooth P q w)

theorem grad_continuous : Continuous B := by
  have hd := (contDiffOn_univ.mp P.G.metric.dot_regular).continuous
  have hi := (contDiffOn_univ.mp P.G.metric.inverse_regular).continuous
  have he : Continuous (P.G.metric.grad f) := hi.clm_apply (hf.continuous_fderiv (by simp))
  exact ((hd.clm_apply he).clm_apply he).sqrt

theorem mixed_continuous (i : Fin 3) : Continuous (mixedEntry P q w f i) := by
  have hc := (contDiffOn_univ.mp (data P).patch.chart.smooth_christoffel).continuous
  have hv := (project_smooth P q w).continuous
  have h₁ := hf.continuous_fderiv (by simp)
  have h₂ := (hf.fderiv_right (m := (∞:ℕ∞ω)) (by simp)).continuous_fderiv (by simp)
  exact ((h₂.clm_apply (continuous_const (y := axis i))).clm_apply hv).sub
    (h₁.clm_apply ((hc.clm_apply (continuous_const (y := axis i))).clm_apply hv))

end Curvature.Initial.RowProjection
