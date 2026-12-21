import Curvature.Hilbert.EndCutoffs.Local

/-!
# A finite chart system for a normal-flow family

Definition 136.1 (`st:classical-lapse:family`), conditions (A1)–(A3).
The smaller regions are used for the coordinate norms. Smoothness
and metric comparison concern the full targets. The single end gives
the data of (C1) as soon as a comparison is known.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

def Ω {N : ℕ} : Fin (N+1) → Region :=
  Fin.cases (exterior 2) fun _ => Weighted.ball 1

@[simp] theorem Ω_zero {N : ℕ} : Ω (0 : Fin (N+1)) = exterior 2 := rfl
@[simp] theorem Ω_succ {N : ℕ} (i : Fin N) : Ω i.succ = Weighted.ball 1 := rfl

structure Atlas (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] (N : ℕ) where
  chart : Fin (N+1) → OpenPartialHomeomorph M X
  atlas : ∀ i, chart i ∈ maximalAtlas I ∞ M
  end_target : (chart 0).target = (exterior 1 : Set X)
  closed : IsClosed (closedTail (chart 0) 2)
  ball_target : ∀ i : Fin N, (chart i.succ).target = ball 0 2
  cover : ∀ p : M, ∃ i, p ∈ (chart i).source ∧ chart i p ∈ Ω i

namespace Atlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ} (A : Atlas M N)

def smaller (i : Fin (N+1)) := (A.chart i).source ∩ A.chart i ⁻¹' (Ω i : Set X)

theorem smaller_open (i : Fin (N+1)) : IsOpen (A.smaller i) :=
  (A.chart i).continuousOn.isOpen_inter_preimage (A.chart i).open_source (Ω i).isOpen

theorem subset (i : Fin (N+1)) : (Ω i : Set X) ⊆ (A.chart i).target := by
  cases i using Fin.cases with
  | zero =>
    rw [A.end_target]
    exact fun _ hx => lt_trans (by norm_num : (1:ℝ) < 2) hx
  | succ j =>
    rw [A.ball_target]
    intro x hx
    rw [mem_ball,dist_zero_right]
    exact lt_trans (show ‖x‖ < 1 from hx) (by norm_num)

theorem image (i : Fin (N+1)) : A.chart i '' A.smaller i = (Ω i : Set X) := by
  refine Set.Subset.antisymm (image_subset_iff.mpr (fun _ hx => hx.2)) ?_
  intro y hy
  have ht := A.subset i hy
  exact ⟨_,⟨(A.chart i).map_target ht,show A.chart i ((A.chart i).symm y) ∈ Ω i by
    rwa [(A.chart i).right_inv ht]⟩,(A.chart i).right_inv ht⟩

theorem tail_closed {R : ℝ} (hR : 2 ≤ R) : IsClosed (closedTail (A.chart 0) R) := by
  let c := A.chart 0
  have he : closedTail c R = closedTail c 2 ∩ (c.source ∩ c ⁻¹' (Weighted.ball R : Set X))ᶜ := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,hR.trans h.2⟩,fun hn => h.2.not_gt hn.2⟩,
      fun h => ⟨h.1.1,le_of_not_gt fun hn => h.2 ⟨h.1.1,hn⟩⟩⟩
  rw [he]
  exact A.closed.inter (c.continuousOn.isOpen_inter_preimage c.open_source
    (Weighted.ball R).isOpen).isClosed_compl

def endChart (_ : Fin 1) := A.chart 0

def cutoff := Hilbert.endFunction A.endChart

theorem core_compact (R : ℝ) : IsCompact (endCore A.endChart R) := by
  let K := closedBall (0 : X) R ∩ {y : X | 2 ≤ ‖y‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have he : IsCompact ((A.chart 0).symm '' K) := by
    refine hk.image_of_continuousOn ((A.chart 0).continuousOn_symm.mono ?_)
    rw [A.end_target]
    exact fun _ hx => (by norm_num : (1:ℝ) < 2).trans_le hx.2
  have hb (i : Fin N) : IsCompact ((A.chart i.succ).symm '' closedBall (0 : X) 1) := by
    refine (isCompact_closedBall _ _).image_of_continuousOn
      ((A.chart i.succ).continuousOn_symm.mono ?_)
    rw [A.ball_target]
    exact closedBall_subset_ball (by norm_num)
  refine (he.union (isCompact_iUnion hb)).of_isClosed_subset (Green.endCore_closed _ _) ?_
  intro x hx
  obtain ⟨i,hi,hx'⟩ := A.cover x
  cases i using Fin.cases with
  | zero =>
    have hn : ‖A.chart 0 x‖ ≤ R := le_of_not_gt fun hn =>
      hx (mem_iUnion.mpr ⟨0,hi,hn⟩)
    exact Or.inl ⟨A.chart 0 x,⟨mem_closedBall_zero_iff.mpr hn,
      (show 2 < ‖A.chart 0 x‖ from hx').le⟩,(A.chart 0).left_inv hi⟩
  | succ j =>
    exact Or.inr (mem_iUnion.mpr ⟨j,A.chart j.succ x,mem_closedBall_zero_iff.mpr
      (show ‖A.chart j.succ x‖ < 1 from hx').le,(A.chart j.succ).left_inv hi⟩)

def ends {g : BilinearField I M} (hg : IsRiemannian I g) {L : ℝ}
    (hc : Comparison g (A.chart 0) (A.chart 0).source L) :
    Hilbert.ControlledEnds hg 1 1 L where
  radius := le_rfl
  one := hc.one
  chart := A.endChart
  atlas _ := A.atlas 0
  target _ := A.end_target
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  closed _ _ h := A.tail_closed (by simpa using h)
  compact R _ := A.core_compact R
  comparison _ := hc

end Atlas
end Curvature.ClassicalLapse
