import Curvature.Weighted.Elliptic.GraphRecovery.Collar

/-!
# Smooth partition cutoffs and compactly supported derivatives

In `st:fm016-3:graph-recovery`, the value of an end cutoff need
not have compact support. Its first and second derivatives are
supported in the same fixed compact portion of the chart.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Extension.Ball.Density (D₂ D₁_continuous D₂_continuous)
namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) {x : X}

def η (x : X) := A.scalarPiece 1 q x

theorem η_chart (hx : x ∈ (A.chart q).target) :
    A.η q x = A.ζ q ((A.chart q).symm x) := by
  rw [η,A.scalarPiece_on q 1 hx,Pi.one_apply,mul_one]

theorem η_zero (hx : x ∉ A.zone q) : A.η q =ᶠ[𝓝 x] fun _ => 0 :=
  ((A.closed_image q).isOpen_compl.eventually_mem hx).mono fun _ hy => A.piece_off q _ hy

theorem η_smooth : ContDiff ℝ ∞ (A.η q) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ (A.chart q).target
  · exact ((A.cutoff_smooth q).contDiffAt ((A.chart q).open_target.mem_nhds hx)).congr_of_eventuallyEq
      (((A.chart q).open_target.eventually_mem hx).mono fun _ h => A.η_chart q h)
  · exact contDiffAt_const.congr_of_eventuallyEq (A.η_zero q fun h => hx (A.image_target q h))

theorem η_range (x : X) : A.η q x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ (A.chart q).target
  · rw [A.η_chart q hx]; exact A.range _ _
  · rw [(A.η_zero q (x := x) (fun h => hx (A.image_target q h))).eq_of_nhds]
    exact ⟨le_rfl,zero_le_one⟩

theorem η_constant (hx : x ∉ A.compactZone q) :
    ∃ c : ℝ, A.η q =ᶠ[𝓝 x] fun _ => c := by
  by_cases hz : x ∈ A.zone q
  · have hh : 4*A.R₀ < ‖x‖ := by
      exact lt_of_not_ge fun h => hx ⟨hz,by rwa [Metric.mem_closedBall,dist_zero_right]⟩
    cases q with
    | inr j =>
      have he : x ∈ Metric.ball (0:X) 2 := A.zone_control (.inr j) hz
      rw [Metric.mem_ball,dist_zero_right] at he
      exfalso
      linarith [A.radius]
    | inl i =>
      refine ⟨1,?_⟩
      filter_upwards [(exterior (2*A.R₀)).isOpen.mem_nhds
        (show x ∈ exterior (2*A.R₀) by change 2*A.R₀ < ‖x‖; linarith [A.radius])] with y hy
      change 2*A.R₀ < ‖y‖ at hy
      have ht := (A.end_mem i).mpr (show A.R₀ < ‖y‖ by linarith [A.radius])
      rw [A.η_chart (.inl i) ht]
      refine A.plateau i _ ⟨(A.ends i).map_target ht,?_⟩
      change 2*A.R₀ < ‖A.ends i ((A.ends i).symm y)‖
      rwa [(A.ends i).right_inv ht]
  · exact ⟨0,A.η_zero q hz⟩

theorem η_support : HasCompactSupport (D₁ (A.η q)) ∧ HasCompactSupport (D₂ (A.η q)) := by
  have hh (x : X) (hx : x ∉ A.compactZone q) :
      fderiv ℝ (A.η q) =ᶠ[𝓝 x] fun _ => 0 := by
    obtain ⟨c,hc⟩ := A.η_constant q hx
    filter_upwards [hc.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq,fderiv_const_apply]
  constructor
  · refine HasCompactSupport.of_support_subset_isCompact (A.compactZone_compact q) fun x hx => ?_
    by_contra hn
    apply hx
    rw [D₁,(hh x hn).eq_of_nhds]
    exact PiLp.ext fun _ => rfl
  · refine HasCompactSupport.of_support_subset_isCompact (A.compactZone_compact q) fun x hx => ?_
    by_contra hn
    apply hx
    rw [D₂,(hh x hn).fderiv_eq,fderiv_const_apply]
    exact PiLp.ext fun _ => PiLp.ext fun _ => rfl

theorem η_grad_exists : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖D₁ (A.η q) x‖ ≤ C := by
  obtain ⟨C,h⟩ := (A.η_support q).1.exists_bound_of_continuous (D₁_continuous (A.η_smooth q))
  exact ⟨C,(norm_nonneg _).trans (h 0),h⟩

def ηGrad := (A.η_grad_exists q).choose
def ηHess := eLpNorm (D₂ (A.η q)) 4 volume

theorem ηGrad_nonneg : 0 ≤ A.ηGrad q := (A.η_grad_exists q).choose_spec.1
theorem ηGrad_bound (x : X) : ‖D₁ (A.η q) x‖ ≤ A.ηGrad q := (A.η_grad_exists q).choose_spec.2 x
theorem ηHess_finite : A.ηHess q < ⊤ :=
  ((D₂_continuous (A.η_smooth q)).memLp_of_hasCompactSupport (A.η_support q).2).2

end CoreAtlas
end Curvature.Weighted.Elliptic
