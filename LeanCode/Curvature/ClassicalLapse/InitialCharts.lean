import Curvature.ClassicalLapse.InitialCharts.Core

/-!
# Initial chart and Sobolev choices

Lemma `st:fd207-2:initial-charts`. Both choices use only the
initial datum and the given end. The Sobolev partition and the
chain are constructed on the original end, before rescaling.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix)
open Extension.Classical (entries MemW MatArray)
open Green (Comparison)
open Sobolev (classicalGradient directional axis)
open Weighted (exterior Region vol derivative JetIndex)
local notation "I" => 𝓘(ℝ,X)
variable {D : MaximalData}
namespace EndData

open InitialCharts (Patch)
variable (H : EndData D)

theorem initial_charts : Nonempty (InitialCharts H) := by
  classical
  have hc := (H.caps (by linarith [H.pos] : H.R < 2*H.R)).2.1
  obtain ⟨N,P,hP⟩ := InitialCharts.Patch.cover (D := D) hc
  let A : Atlas D.M N := {
    chart := Fin.cases (motive := fun _ => OpenPartialHomeomorph D.M X)
      H.endChart (fun i : Fin N => (P i).chart)
    atlas := by
      intro i
      cases i using Fin.cases with
      | zero => exact H.end_atlas
      | succ i => exact (P i).chart_atlas
    end_target := H.end_target
    closed := H.end_closed
    ball_target := fun i => (P i).target
    cover := by
      intro p
      by_cases h : p ∈ Green.endTail H.Φ (2*H.R)
      · exact ⟨0,H.end_tail p h⟩
      obtain ⟨i,hi⟩ := hP p h
      exact ⟨i.succ,hi⟩ }
  have ho (i : Fin (N+1)) : ∃ c, Comparison D.g (A.chart i) (A.chart i).source c := by
    cases i using Fin.cases with
    | zero => exact ⟨_,H.end_comparison⟩
    | succ i => exact (P i).comparable
  choose L hL using ho
  obtain ⟨c,hc⟩ := (Set.finite_range L).bddAbove
  have hl (i) : L i ≤ c := hc (mem_range_self i)
  have hc' : 1 ≤ c := (hL 0).one.trans (hl _)
  obtain ⟨S,_,hs⟩ := H.ends.sobolev
  refine ⟨⟨N,A,c,hc',?_,?_,?_,S,hs,H.end_source,fun p _ => H.end_eq p,?_⟩⟩
  · intro i
    refine ⟨Subset.rfl,hc',fun y hy v => ?_⟩
    obtain ⟨ha,hb⟩ := (hL i).bound y hy v
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (hL i).positive (hl i)) (sq_nonneg _)).trans ha,
      hb.trans (mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _))⟩
  · intro q i
    cases i using Fin.cases with
    | zero => exact H.end_first q
    | succ i => exact (P i).first q
  · intro q i
    cases i using Fin.cases with
    | zero => exact H.end_second q
    | succ i => exact (P i).second q
  · intro i
    exact ⟨(P i).extension.1,(P i).outer,(P i).atlas,(P i).extension.2,fun _ _ => rfl⟩

end EndData
end Curvature.ClassicalLapse
