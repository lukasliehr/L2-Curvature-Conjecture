import Curvature.Initial.StripParabolic.Fast
import Curvature.Initial.StripParabolic.Normal

/-!
# Bounded graph coefficient jets

Apply the flat-end calculus to the two-by-two metric, its
determinant, and its inverse. Restriction back to the original
closed strip preserves every mixed jet.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open IncomingCoefficients (B)
open Continuity (rho a)
open MeasurableScale (Data jet)

open GraphExtension (plus Phi_at slope_at)
open GraphExtension.Decay (Fast)
open Parabolic.Graph (strip)
open RicciCoordinates (form Mat)

structure Asymptotic (r : ℝ) (U : Set Label) (m : Label → ℝ) (a : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ m U
  fast : Fast r m a

namespace Asymptotic

variable {r : ℝ} {a b : ℝ} {U : Set Label} {m n : Label → ℝ}

theorem mul (h : Asymptotic r U m a) (k : Asymptotic r U n b) :
    Asymptotic r U (fun z => m z * n z) (a*b) :=
  ⟨h.smooth.mul k.smooth,h.fast.mul k.fast⟩

theorem sub (h : Asymptotic r U m a) (k : Asymptotic r U n b) :
    Asymptotic r U (fun z => m z - n z) (a-b) :=
  ⟨h.smooth.sub k.smooth,h.fast.sub k.fast⟩

theorem neg (h : Asymptotic r U m a) :
    Asymptotic r U (fun z => -m z) (-a) :=
  ⟨h.smooth.neg,h.fast.apply contDiff_id.neg⟩

theorem inv (h : Asymptotic r U m a) (ha : a ≠ 0) (hn : ∀ z ∈ U, m z ≠ 0) :
    Asymptotic r U (fun z => (m z)⁻¹) a⁻¹ :=
  ⟨h.smooth.inv hn,h.fast.inv ha⟩

theorem sqrt (h : Asymptotic r U m a) (ha : a ≠ 0) (hn : ∀ z ∈ U, m z ≠ 0) :
    Asymptotic r U (fun z => √(m z)) (√a) :=
  ⟨h.smooth.sqrt hn,h.fast.map (contDiffAt_id.sqrt ha)⟩

end Asymptotic

namespace Chart

variable {r c : ℝ} {g k : Field} {f : Label → ℝ} (h : GraphExtension.Chart g k r c f)

include h

theorem entry (i j : Fin 2) :
    Asymptotic r (strip (Iio c)) (fun w => metric g f w i j) ((1 : Mat 2) i j) := by
  refine ⟨h.smooth_metric_entry i j,?_⟩
  have he := (h.induced_metric_fast.clm_apply (Fast.const (axis i))).clm_apply
    (Fast.const (axis j))
  change Fast r (fun w => form (metric g f w) (axis i) (axis j))
    (form (1 : Mat 2) (axis i) (axis j)) at he
  have hh (G : Mat 2) : form G (axis i) (axis j) = G i j :=
    RicciCoordinates.form_axis _ i j
  rw [funext (fun w => hh (metric g f w)),hh] at he
  exact he

theorem det :
    Asymptotic r (strip (Iio c)) (fun w => (metric g f w).det) 1 := by
  have he := ((entry h 0 0).mul (entry h 1 1)).sub ((entry h 0 1).mul (entry h 1 0))
  simp only [Matrix.one_apply,if_true,Fin.zero_ne_one,if_false,Ne.symm Fin.zero_ne_one,
    one_mul,zero_mul,sub_zero] at he
  simp only [Matrix.det_fin_two]
  exact he

theorem det_pos (w : Label) : 0 < (metric g f w).det :=
  (Parabolic.Graph.gamma_positive (h.prepared.positive _) _).det_pos

theorem density : Asymptotic r (strip (Iio c)) (rho g f) 1 := by
  have he := (det h).sqrt one_ne_zero (fun w _ => (det_pos h w).ne')
  rw [Real.sqrt_one] at he
  exact he

theorem inverse (i j : Fin 2) :
    ∃ a : ℝ, Asymptotic r (strip (Iio c)) (fun w => (metric g f w)⁻¹ i j) a := by
  have he := (det h).inv one_ne_zero (fun w _ => (det_pos h w).ne')
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ⟨_,he.mul (entry h 1 1)⟩
  · exact ⟨_,he.mul (entry h 0 1).neg⟩
  · exact ⟨_,he.mul (entry h 1 0).neg⟩
  · exact ⟨_,he.mul (entry h 0 0)⟩

theorem bounded {m : Label → ℝ} {x : ℝ} (ha : Asymptotic r (strip (Iio c)) m x) :
    Bounded r m :=
  fast_bounded (by linarith [h.lower]) h.rising.open_strip h.subset ha.smooth ha.fast

end Chart

structure Jets (r : ℝ) (g : Field) (f dt : Label → ℝ) : Prop where
  lapse : Bounded r (fun w => (a g f dt w)⁻¹)
  density : Bounded r (rho g f)
  reciprocal : Bounded r (fun w => (rho g f w)⁻¹)
  metric : ∀ i j, Bounded r (fun w => (metric g f w)⁻¹ i j)
  drift : ∀ i, Bounded r (V g f dt i)

theorem jets {r c : ℝ} {g k : Field} {f dt : Label → ℝ}
    (h : GraphExtension.Geometry r c g k f dt) : Jets r g f dt := by
  let U := strip (Iio c)
  let F := plus f
  let m := GraphExtension.lapse c g F ∘ Φ F
  let n := GraphExtension.normal c g F ∘ Φ F
  have hm : Asymptotic r U m 1 :=
    ⟨h.chart.smooth_lapse.comp h.chart.rising.smooth_Φ h.chart.maps,h.chart.lapse_fast⟩
  have hm' := hm.inv one_ne_zero (by
    intro w hw
    rw [show m w = _ from h.chart.lapse_value hw,a]
    exact (div_pos (h.chart.rising.positive _ hw) (Parabolic.Graph.W_pos (h.chart.prepared.positive _) _)).ne')
  have hd := Chart.density h.chart
  have hd' := hd.inv one_ne_zero (fun w _ => (Real.sqrt_pos.mpr (Chart.det_pos h.chart w)).ne')
  have he (w : Label) (hw : w ∈ box r) : metric g f w = metric g F w := by
    rcases w with ⟨s,y⟩
    simp only [F,metric,Phi_at hw.1.1,slope_at hw.1.1]
  have hl (w : Label) (hw : w ∈ box r) : a g f dt w = m w := by
    rcases w with ⟨s,y⟩
    rw [← h.agreement.lapse _ hw]
    simp only [m,Function.comp_apply,F,Phi_at hw.1.1]
  refine ⟨bounded_congr (Chart.bounded h.chart hm') (fun w hw => congrArg Inv.inv (hl w hw)),
    bounded_congr (Chart.bounded h.chart hd) ?_,
    bounded_congr (Chart.bounded h.chart hd') ?_,?_,?_⟩
  · intro w hw
    rw [rho,rho,he _ hw]
  · intro w hw
    simp only [rho,he w hw,F]
  · intro i j
    obtain ⟨_,hi⟩ := Chart.inverse h.chart i j
    refine bounded_congr (Chart.bounded h.chart hi) fun w hw => ?_
    simp only [he w hw,F]
  · intro i
    let T := (EuclideanSpace.proj (𝕜 := ℝ) i).comp horizontal
    have hn : Asymptotic r U (fun w => T (n w)) (T (axis (Fin.last 2))) :=
      ⟨T.contDiff.comp_contDiffOn
        (h.chart.smooth_normal.comp h.chart.rising.smooth_Φ h.chart.maps),
        h.chart.normal_fast.linear T⟩
    refine bounded_congr (Chart.bounded h.chart (hm.mul hn).neg) fun w hw => ?_
    have hh : Parabolic.Graph.normal g f w = n w := by
      rcases w with ⟨s,y⟩
      rw [← h.agreement.normal _ hw]
      simp only [n,Function.comp_apply,F,Phi_at hw.1.1]
    simp only [V,B,PiLp.smul_apply,smul_eq_mul,hl w hw,hh]
    rfl

end Curvature.Initial.StripParabolic
