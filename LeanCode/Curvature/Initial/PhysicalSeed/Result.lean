import Curvature.Initial.PhysicalSeed.Optical
import Curvature.Initial.PhysicalSeed.Orientation
import Curvature.Initial.SignedChart
import Curvature.Initial.Annulus.Defects.Assembly

/-!
# Uniform bounds and the two metrics of the physical seed
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

open Optical.PreparedInitial (Regular M₀)
open SelectedAngular (globalSize roundSize)
open Bounds (deviation)
open Annulus.Defects (comparison)

variable {b : ℝ}

/-- The seed simultaneously uses the joined physical metric g
and the auxiliary metric h. The amplitudes use the same phase. -/
structure Result (g h : Field) (u : Seed) (b : ℝ) : Prop where
  data : Inversion.Data g h u (3/2)
  small : b ∈ Icc (0:ℝ) (1/8)
  close : globalSize (deviation u) ≤ ENNReal.ofReal b
  chart : ∀ w, SeedChart.Result u w b
  coordinate : ∀ σ, Regular (p u σ)
  init : PhaseFields u (M₀ u)
  signed : ∀ σ, PhaseFields (p u σ) (M₀ u)
  estimates : ∀ σ, SignedChart.MetricBounds g (p u σ) 2
  speed : ∀ σ w x, 3/(4*√2) ≤ c g u σ (x,w)
  agree : ∀ x : Space, ‖x‖ < 3/4 → h =ᶠ[𝓝 x] g

namespace Result
variable (H : Result g h u b)
include H

theorem round : (⨆ x, roundSize (deviation u) x) ≤ ENNReal.ofReal b :=
  le_self_add.trans H.close

theorem physical (σ : Sign) : Bounds.Regular g (p u σ) :=
  ⟨H.data.physical,(H.signed σ).smooth,Optical.PreparedInitial.first_ne (H.coordinate σ)⟩

theorem auxiliary (σ : Sign) : Bounds.Regular h (p u σ) :=
  ⟨H.data.background,(H.signed σ).smooth,Optical.PreparedInitial.first_ne (H.coordinate σ)⟩

theorem reference : Inversion.Data h h u (3/2) :=
  { H.data with physical := H.data.background }

theorem on_core (σ : Sign) (w : Sphere) (hx : ‖x‖ < 3/4) :
    (H.auxiliary σ).a w x = (H.physical σ).a w x ∧
    (H.auxiliary σ).N w x = (H.physical σ).N w x ∧
    (H.auxiliary σ).theta w x = (H.physical σ).theta w x :=
  core (H.auxiliary σ) (H.physical σ) (H.agree x hx) w

theorem orientation (σ : Sign) (w : Sphere) (x : Space) :
    0 < futureRate g u σ w x ∧ futureRate g u σ w x = c g u σ (x,w) ∧
    -(rate g u σ w x)^2 + (c g u σ (x,w))^2 = 0 ∧
    opticalN σ (H.physical σ) w x = σ.val • (H.physical σ).N w x ∧
    ∀ v z, opticalForm σ (H.physical σ) w x v z = σ.val * (H.physical σ).theta w x v z :=
  ⟨(future σ).symm ▸ speed_pos σ (H.physical σ) w x,
    future σ,null σ,optical_normal σ _ w x,optical_form σ _ w x⟩

end Result

theorem result (hg : Inversion.Metric g) (hh : Inversion.Metric h) (hell : comparison g)
    (hcore : ∀ x : Space, ‖x‖ ≤ 3/4 → h x = g x)
    (hout : ∀ x : Space, 1 ≤ ‖x‖ → h x = 1)
    (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (he : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)
    (hb : b ∈ Icc (0:ℝ) (1/8)) (hc : globalSize (deviation u) ≤ ENNReal.ofReal b) :
    Result g h u b := by
  have ha : ChartBounds u 2 := by simpa only [Optical.NormalData.signed_plus] using SignedChart.charts hs hb hc plus
  have hr := coordinates ha
  have hB := prepare hs he ha
  have hd : Inversion.Data g h u (3/2) :=
    ⟨hg,hh,by norm_num,hs,Optical.PreparedInitial.first_ne hr,
      fun x hx => hout x (le_trans (by norm_num : (1:ℝ) ≤ 3/2) hx),he⟩
  have hG := SignedChart.gradient hs hb hc
  refine ⟨hd,hb,hc,SeedChart.chart hs hb hc,fun σ => coordinates
    (SignedChart.charts hs hb hc σ),initial hs (by simpa only [Optical.NormalData.signed_plus] using hG plus) ha hB,
    fun σ => ⟨hB.nonnegative,Inversion.p_smooth hd σ,hG σ,hessian hB σ,
      SignedChart.charts hs hb hc σ⟩,SignedChart.metric_charts hs hb hc hell,?_,?_⟩
  · intro σ w x
    have H : Bounds.Regular g (p u σ) :=
      ⟨hg,Inversion.p_smooth hd σ,Inversion.p_regular hd σ⟩
    exact speed_lower σ H w x (fun v => (hell x v).2) (hG σ w x).1
  · intro x hx
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact hcore y (le_of_lt hy)

end Curvature.Initial.PhysicalSeed
