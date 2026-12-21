import Curvature.Registration.BoostImprovement.Cap
import Curvature.Registration.BoostImprovement.SliceChart
import Curvature.Registration.BoostImprovement.Pointwise
import Curvature.Registration.BranchLocal

/-!
# Uniform estimates along a working branch

For `st:fd034-2:boost-improvement`, apply the coordinate estimates for
each second form to the same Euclidean ball. Every smaller ball in
the slice is permitted, so that later time slices may all be
restricted to the ball at the starting time.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace TerminalSetting.Branch
attribute [local instance] Change.charts Change.manifold
open BoostImprovement
local notation "D" => 𝓘(ℝ,Model)
variable {d} {A : TerminalSetting d} {a : ℝ} (B : Branch A a)


theorem excess_smooth : ContDiffOn ℝ 1 B.excess (p.E a) := by
  let ν := Boost.value I I' g g' t τ (d.reference.y.invFun ∘ A.Y)
  have hc : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ ν (B.P '' p.E a) :=
    fun _ h => (d.regular_boost B.local_graph.isometry h).contMDiffWithinAt
  have hh : ContDiffOn ℝ ∞ (ν ∘ B.P) (p.E a) :=
    contMDiffOn_iff_contDiffOn.mp (hc.comp B.local_graph.smooth (mapsTo_image _ _))
  exact (hh.sub contDiffOn_const).of_le (by simp)

theorem slice_estimate (s : ℝ) (hs : s ∈ Ioc a 0) (r : ℝ) (hr : r ≤ p.r s) :
    SliceEstimate p a B.excess s r := by
  have h₀ : p.b₀ ≤ s := B.start.1.trans hs.1.le
  have hR := hr.trans (p.radius_bounds (t := s) ⟨h₀,hs.2⟩).2
  have hs' : s ∈ J.carrier := by
    rw [d.physical.interval,p.lower_terminal A.terminal,p.upper_terminal A.terminal]
    exact ⟨(le_max_left _ _).trans h₀,hs.2⟩
  let i : J := ⟨s,hs'⟩
  let C := B.cutChart B.local_graph.open_image B.local_graph.smooth i hs
  have hball : ball (0:X) r ⊆ C.source := ball_subset_ball hr
  have he (x : X) (hx : x ∈ ball (0:X) r) : (s,x) ∈ p.E a :=
    slice_mem hs (ball_subset_ball hr hx)
  obtain ⟨hk,hk'⟩ := d.physical_k C hball (by
    intro x hx v
    rw [B.cut_form B.local_graph.open_image B.local_graph.smooth (s := i)
      hs (ball_subset_ball hr hx)]
    have hb := (B.geometry (he x hx)).metric v
    have hg : p.M ≤ p.G := by unfold CapParameters.G; linarith [p.one_le]
    exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _))⟩)
  have hh : ContinuousOn (fun x => B.h (s,x)) (ball (0:X) r) :=
    B.local_graph.height_smooth.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn he
  obtain ⟨hq,hq'⟩ := d.reference.tilted_k A.terminal d.reference_bound hR
    (continuousOn_iff_continuous_restrict.mp hh).measurable (fun x hx => B.height _ (he x hx))
  refine ⟨_,_,hk,hk',hq,hq',?_⟩
  intro x hx
  have hz := he x hx
  have hy : t (B.P (s,x)) = i.val := B.time hz
  have hn := (B.boost_eq hz).trans_le (B.boost _ hz)
  have H := d.pointwise_boost hz (B.uniqueDiff _ hz)
    ((B.local_graph.smooth _ hz).mdifferentiableWithinAt (by simp))
    (fun _ hw => B.time hw) B.local_graph.isometry (mem_image_of_mem _ hz) (s := i) hy hn
    (B.geometry hz)
  have hc : (C.toFun x) = (⟨B.P (s,x),hy⟩ : Leaf J t i) :=
    Subtype.ext (B.cut_apply (s := i) hs (ball_subset_ball hr hx))
  dsimp only [majorant,Function.comp_apply,vertical]
  rw [hc]
  dsimp only [TerminalSetting.comparison,Function.comp_apply] at H
  rw [B.value hz] at H
  exact H

theorem coordinate_speed {z : Model} (hz : z ∈ p.E a) :
    mvfderiv I (Einstein.spacePart ∘ d.reference.y.toFun ∘ d.reference.y.invFun ∘ A.Y) (B.P z) =
      mvfderiv I (spatial A.Y) (B.P z) := by
  apply Filter.EventuallyEq.mfderiv_eq
  filter_upwards [B.local_graph.open_image.mem_nhds (mem_image_of_mem _ hz)] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  simp only [Function.comp_apply,spatial,d.reference.y.right_inv' (B.agrees hw).1]

end TerminalSetting.Branch
end Curvature.Registration
