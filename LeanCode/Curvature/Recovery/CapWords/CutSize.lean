import Curvature.Recovery.CapSetting
import Curvature.Recovery.Order.Cut

/-!
# The sizes of a cut with the independent entries

The quantity `N_m` of Proposition `st:a25-cap-data:restart`, the sum of the ordinary suprema over
the caps of a closed cut `[a,b]` of the `L²` norms of `d^i 𝐑`, `d^(i+1) A`, `d^i TA`, `d^(i+2) B`
and `d^(i+1) TB` for `i ≤ m`. The arrays are those of the cap setting, with the independent lowered
entries. A cut can be a single cap, and then the suprema are the values at this cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j)

/-- The cap of the slab at a time of a cut. -/
abbrev ClosedCut.cap (K : ClosedCut J) (s : K.interval) : J := K.interval.inclusion K.subset s

/-- The quantity `N_m` over a closed cut, with the independent entries of the cap setting. -/
def FramedSlab.cutSize (K : ClosedCut J) (B : Cartan.Potential I M) (m : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (m + 1), ⨆ s : K.interval,
    (h.leaves.slice 2 (jet C i (curvatureField C)) (K.cap s) +
      h.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) (K.cap s) +
      h.leaves.slice 2 (jet C i (time C (upper C.spatialA))) (K.cap s) +
      h.leaves.slice 2 (jet C (i + 2) (upper B.B)) (K.cap s) +
      h.leaves.slice 2 (jet C (i + 1) (time C (upper B.B))) (K.cap s))

/-- The norms of the curvature and of the connection at one cap of the cut. -/
theorem FramedSlab.slice_le_cutSize (K : ClosedCut J) (B : Cartan.Potential I M) {i m : ℕ}
    (hi : i ≤ m) (s : K.interval) :
    h.leaves.slice 2 (jet C i (curvatureField C)) (K.cap s) ≤ h.cutSize K B m ∧
      h.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) (K.cap s) ≤ h.cutSize K B m := by
  have hs := (le_iSup (fun s : K.interval =>
    h.leaves.slice 2 (jet C i (curvatureField C)) (K.cap s) +
      h.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) (K.cap s) +
      h.leaves.slice 2 (jet C i (time C (upper C.spatialA))) (K.cap s) +
      h.leaves.slice 2 (jet C (i + 2) (upper B.B)) (K.cap s) +
      h.leaves.slice 2 (jet C (i + 1) (time C (upper B.B))) (K.cap s)) s).trans
    (Finset.single_le_sum (f := fun i => ⨆ s : K.interval,
      (h.leaves.slice 2 (jet C i (curvatureField C)) (K.cap s) +
        h.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) (K.cap s) +
        h.leaves.slice 2 (jet C i (time C (upper C.spatialA))) (K.cap s) +
        h.leaves.slice 2 (jet C (i + 2) (upper B.B)) (K.cap s) +
        h.leaves.slice 2 (jet C (i + 1) (time C (upper B.B))) (K.cap s)))
      (fun _ _ => zero_le) (Finset.mem_range_succ_iff.mpr hi))
  exact ⟨((le_self_add.trans le_self_add).trans (le_self_add.trans le_self_add)).trans hs,
    ((le_add_self.trans le_self_add).trans (le_self_add.trans le_self_add)).trans hs⟩

/-- On a single cap `N_m` is the ordered size of the cap. -/
theorem FramedSlab.cutSize_point (B : Cartan.Potential I M) (m : ℕ) (s : J) :
    h.cutSize (.point s) B m = h.orderedSize B m s := by
  have hu (r : (ClosedCut.point s).interval) : (ClosedCut.point s).cap r = s :=
    Subtype.ext (le_antisymm r.property.2 r.property.1)
  haveI : Nonempty (ClosedCut.point s).interval := ⟨⟨s.val,left_mem_Icc.mpr le_rfl⟩⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hu,ciSup_const]

end Curvature.Recovery
