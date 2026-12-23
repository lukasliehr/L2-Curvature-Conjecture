import Curvature.ProductSlab.Impulse.StripLinear
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Weak wave equations on a smaller time interval

For `st:fd161-2:spectral-impulses`. A test on the open strip over `(c,d) ⊆ (a,b)` is a test on the
larger strip by zero extension. This commutes with derivatives, with multiplication by smooth
coefficients and with the transpose of the wave operator. Hence the equations `∂_tφ = nW` and
`□φ = F` restrict to the smaller interval.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.Wave.Normal.NormalMetric

/-- A normal metric on a smaller time interval. -/
def restrict {a b c d Λ : ℝ} (N : NormalMetric a b Λ) (h : c < d) (hs : Icc c d ⊆ Icc a b) :
    NormalMetric c d Λ where
  n := N.n
  g := N.g
  lt := h
  one_le := N.one_le
  smooth_n := N.smooth_n.mono (prod_mono hs subset_rfl)
  smooth_g := N.smooth_g.mono (prod_mono hs subset_rfl)
  lapse hp := N.lapse ⟨hs hp.1,hp.2⟩
  symm hp := N.symm ⟨hs hp.1,hp.2⟩
  bounds hp := N.bounds ⟨hs hp.1,hp.2⟩

section Coefficients

variable {a b c d Λ : ℝ} (N : NormalMetric a b Λ) (h : c < d) (hs : Icc c d ⊆ Icc a b)

theorem restrict_ρ (p : Point 3) : (N.restrict h hs).ρ p = N.ρ p := rfl

theorem restrict_μ (p : Point 3) : (N.restrict h hs).μ p = N.μ p := by
  unfold μ
  rw [restrict_ρ]
  rfl

theorem restrict_h (p : Point 3) : (N.restrict h hs).h p = N.h p := by
  unfold NormalMetric.h
  rw [restrict_ρ]
  rfl

end Coefficients

end Curvature.Wave.Normal.NormalMetric

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (HomOne Graph mulTest mulTest_apply test_deriv)
open Sobolev (enlargeTest)
open Wave (Point)
open Wave.Normal

section Tests

variable {O V : Opens (Point 3)} (hV : V ≤ O)

theorem enlarge_apply (ψ : 𝓓(V, ℝ)) (p : Point 3) : enlargeTest hV ψ p = ψ p := rfl

theorem enlarge_deriv (v : Point 3) (ψ : 𝓓(V, ℝ)) :
    (∂_{v} (enlargeTest hV ψ) : 𝓓(O, ℝ)) = enlargeTest hV (∂_{v} ψ : 𝓓(V, ℝ)) := by
  ext p
  rw [test_deriv,enlarge_apply,test_deriv]
  rfl

theorem enlarge_mul {k l : Point 3 → ℝ} (hk : ContDiffOn ℝ ∞ k O) (hl : ContDiffOn ℝ ∞ l V)
    (h : ∀ p, k p = l p) (ψ : 𝓓(V, ℝ)) :
    mulTest hk (enlargeTest hV ψ) = enlargeTest hV (mulTest hl ψ) := by
  ext p
  rw [mulTest_apply,enlarge_apply,enlarge_apply,mulTest_apply,h p]

theorem enlarge_term {k l : Point 3 → ℝ} (hk : ContDiffOn ℝ ∞ k O) (hl : ContDiffOn ℝ ∞ l V)
    (h : ∀ p, k p = l p) (v w : Point 3) (ψ : 𝓓(V, ℝ)) :
    (∂_{v} (mulTest hk (∂_{w} (enlargeTest hV ψ) : 𝓓(O, ℝ))) : 𝓓(O, ℝ)) =
      enlargeTest hV (∂_{v} (mulTest hl (∂_{w} ψ : 𝓓(V, ℝ))) : 𝓓(V, ℝ)) := by
  rw [enlarge_deriv,enlarge_mul hV hk hl h,enlarge_deriv]

theorem enlarge_sum {ι : Type*} (s : Finset ι) (ψ : ι → 𝓓(V, ℝ)) :
    enlargeTest hV (∑ i ∈ s, ψ i) = ∑ i ∈ s, enlargeTest hV (ψ i) := by
  ext p
  rw [enlarge_apply,FunLike.coe_sum,FunLike.coe_sum,Finset.sum_apply,Finset.sum_apply]
  rfl

theorem enlarge_sub (φ ψ : 𝓓(V, ℝ)) :
    enlargeTest hV (φ - ψ) = enlargeTest hV φ - enlargeTest hV ψ := rfl

end Tests

section Window

variable {a b c d Λ : ℝ} (h : c < d) (hs : Icc c d ⊆ Icc a b)

include h hs in
theorem interior_mono : Ioo c d ⊆ Ioo a b := by
  have h₁ := (hs (left_mem_Icc.mpr h.le)).1
  have h₂ := (hs (right_mem_Icc.mpr h.le)).2
  exact Ioo_subset_Ioo h₁ h₂

include h hs in
/-- The open strip of a window. -/
theorem window_strip : openStrip c d ≤ openStrip a b :=
  prod_mono (interior_mono h hs) subset_rfl

/-- The transposed operators agree on tests of the window. -/
theorem flowTest_enlarge (N : NormalMetric a b Λ) (ψ : 𝓓(openStrip c d, ℝ)) :
    N.flowTest strip_sub (enlargeTest (window_strip h hs) ψ) =
      enlargeTest (window_strip h hs) ((N.restrict h hs).flowTest strip_sub ψ) := by
  unfold NormalMetric.flowTest
  rw [enlarge_sub,enlarge_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [enlarge_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact enlarge_term (window_strip h hs) (N.smooth_h' strip_sub i j)
      ((N.restrict h hs).smooth_h' strip_sub i j)
      (fun p => (congrFun (congrFun (N.restrict_h h hs p) i) j).symm) _ _ ψ
  · exact enlarge_term (window_strip h hs) (N.smooth_μ' strip_sub)
      ((N.restrict h hs).smooth_μ' strip_sub) (fun p => (N.restrict_μ h hs p).symm) _ _ ψ

variable {u v : ℝ → Space → ℂ}

include hs in
theorem time_mono : stripTime c d ≤ stripTime a b := Measure.restrict_mono hs le_rfl

include hs in
theorem _root_.Curvature.ProductSlab.SourceCurve.window (hu : SourceCurve a b u) :
    SourceCurve c d u :=
  let ⟨f,hf⟩ := hu.joint
  ⟨⟨f,hf.measurable,ae_mono (time_mono hs) hf.slices⟩,fun r =>
    (lintegral_mono_set hs).trans_lt (hu.finite r)⟩

/-- The distribution of a curve on a window. -/
theorem stripDist_window (hu : SourceCurve a b u) (ψ : 𝓓(openStrip c d, ℝ)) :
    stripDist a b u (enlargeTest (window_strip h hs) ψ) = stripDist c d u ψ := by
  rw [hu.apply,(hu.window hs).apply]
  rfl

variable {N : NormalMetric a b Λ} {φ W F : ℝ → Space → ℂ}

include h hs in
theorem time_window (hφ : SourceCurve a b φ) (hv : SourceCurve a b v)
    (he : (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ)) =
      stripDist a b v) :
    (∂_{direction (d := 3) 0} (stripDist c d φ) : 𝓓'(openStrip c d, ℂ)) = stripDist c d v := by
  ext ψ
  have hψ := congrArg (fun T : 𝓓'(openStrip a b, ℂ) => T (enlargeTest (window_strip h hs) ψ)) he
  refine Eq.trans ?_ (hψ.trans (stripDist_window h hs hv ψ))
  change (∂_{direction (d := 3) 0} (stripDist c d φ) : 𝓓'(openStrip c d, ℂ)) ψ =
    (∂_{direction (d := 3) 0} (stripDist a b φ) : 𝓓'(openStrip a b, ℂ))
      (enlargeTest (window_strip h hs) ψ)
  rw [Distribution.lineDerivOp_apply_apply,Distribution.lineDerivOp_apply_apply,enlarge_deriv]
  exact (stripDist_window h hs hφ (-(∂_{direction (d := 3) 0} ψ : 𝓓(openStrip c d, ℝ)))).symm

/-- The wave equation holds on every smaller time interval. -/
theorem _root_.Curvature.ProductSlab.WaveEquation.window (H : WaveEquation N φ W F)
    (hφ : SourceCurve a b φ) (hW : SourceCurve a b fun t x => N.n (t,x) • W t x)
    (hF : SourceCurve a b F) : WaveEquation (N.restrict h hs) φ W F where
  time := time_window h hs hφ hW H.time
  box := by
    ext ψ
    have hψ := congrArg (fun T : 𝓓'(openStrip a b, ℂ) => T (enlargeTest (window_strip h hs) ψ))
      H.box
    refine Eq.trans ?_ (hψ.trans (stripDist_window h hs hF ψ))
    change (N.restrict h hs).box strip_sub (stripDist c d φ) ψ =
      N.box strip_sub (stripDist a b φ) (enlargeTest (window_strip h hs) ψ)
    rw [NormalMetric.box_apply,NormalMetric.box_apply]
    refine (stripDist_window h hs hφ _).symm.trans (congrArg (stripDist a b φ) ?_)
    refine (flowTest_enlarge h hs N _).symm.trans (congrArg (N.flowTest strip_sub) ?_)
    exact (enlarge_mul _ (N.metricOn strip_sub).smooth_inv_density
      ((N.restrict h hs).metricOn strip_sub).smooth_inv_density (fun _ => rfl) ψ).symm

end Window

end Curvature.ProductSlab.Impulse
