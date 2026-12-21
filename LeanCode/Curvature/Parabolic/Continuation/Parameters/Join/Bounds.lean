import Curvature.Parabolic.Continuation.Parameters.Join.Local
import Curvature.Parabolic.Continuation.Decay.Basic

/-!
# Compact bounds for the common parameter family

For `sc:paracont:parameters` compare the jets on the intersection
of a restart window and the requested strip. The time intersection
has positive length because every restart precedes the original
final time. Finite sums over windows and compact induction in the
parameter give bounds uniform over the entire plane.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Parameters.Join
open Sobolev (Domain)
open Pointwise (Point strip)
open Windows (Window Cover)
variable {d n : ℕ} {p : Parameters d} {l : p.Λ} {δ : ℝ} {K : Set (Domain d)}

theorem jet_eq (C : Cover p l) (hδ : 0 ≤ δ) {i : ℕ} (hi : i ≤ C.n)
    {x : Point (Domain d)} (hz : x.1 ∈ region p δ)
    (hx : x ∈ strip (C.b i) (C.b i+C.T) C.U) (hs : x.2.1 ≤ p.b+δ) (n : ℕ) :
    iteratedFDerivWithin ℝ n (value p) (strip p.a (p.b+δ) (region p δ)) x =
    iteratedFDerivWithin ℝ n (C.window i hi).family.value (strip (C.b i) (C.b i+C.T) C.U) x := by
  let S := strip (C.b i) (min (C.b i+C.T) (p.b+δ)) (C.U ∩ region p δ)
  have he : x ∈ S := ⟨⟨hx.1,hz⟩,⟨hx.2.1.1,le_min hx.2.1.2 hs⟩,mem_univ _⟩
  have ha := C.last.inside hi
  have hp := C.indices.mp hi
  have ht := C.positive
  have hu : UniqueDiffOn ℝ S :=
    Decay.unique (lt_min (by linarith) (by linarith)) (C.isOpen.inter (region_open p δ))
  have hg : S ⊆ strip p.a (p.b+δ) (region p δ) :=
    prod_mono inter_subset_right (prod_mono (Icc_subset_Icc ha.1 (min_le_right _ _)) Subset.rfl)
  have hw : S ⊆ strip (C.b i) (C.b i+C.T) C.U :=
    prod_mono inter_subset_left (prod_mono (Icc_subset_Icc_right (min_le_left _ _)) Subset.rfl)
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hg' := Decay.unique (p.span.trans_le (le_add_of_nonneg_right hδ)) (region_open p δ)
  rw [← iteratedFDerivWithin_subset hg hu hg' ((smooth p δ).of_le hn) he,
    ← iteratedFDerivWithin_subset hw hu (C.window i hi).family.unique ((C.joint hi).of_le hn) he]
  exact iteratedFDerivWithin_congr ((agrees (C.window i hi)).mono hw) he n

def Bound (p : Parameters d) (δ : ℝ) (v : Fin n → Point (Domain d)) (K : Set (Domain d)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ strip p.a (p.b+δ) K,
    ‖iteratedFDerivWithin ℝ n (value p) (strip p.a (p.b+δ) (region p δ)) x v‖ ≤ B

theorem on_cover (C : Cover p l) (hδ : 0 ≤ δ) (hw : 4*δ ≤ C.T)
    (hk : IsCompact K) (hK : K ⊆ C.U) (v : Fin n → Point (Domain d)) : Bound p δ v K := by
  choose B hB hb using fun i : Fin (C.n+1) =>
    (C.window i.val (Nat.le_of_lt_succ i.isLt)).family.bounded hk hK n v
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hB i,fun x hx => ?_⟩
  obtain ⟨i,hi,hu⟩ := near C (inside C hw hx.2.1)
  have hs := mem_of_mem_nhdsWithin (show x.2.1 ∈ Ici p.a from hx.2.1.1) hu
  have hz : x.1 ∈ region p δ := ⟨l,C,hK hx.1,hw⟩
  have he : x ∈ strip (C.b i) (C.b i+C.T) C.U := ⟨hK hx.1,hs,mem_univ _⟩
  rw [jet_eq C hδ hi hz he hx.2.1.2 n]
  let j : Fin (C.n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (hb j x ⟨hx.1,hs,mem_univ _⟩).trans
    (Finset.single_le_sum (f := B) (fun k _ => hB k) (Finset.mem_univ j))

theorem bounded (p : Parameters d) (hδ : 0 ≤ δ) :
    Decay.Bounded p.a (p.b+δ) (region p δ) (value p) := by
  intro K hk hK n v
  refine hk.induction_on (p := Bound p δ v) ⟨0,le_rfl,fun _ hx => (notMem_empty _ hx.1).elim⟩
    ?_ ?_ ?_
  · rintro S V hs ⟨B,hB,hb⟩
    exact ⟨B,hB,fun x hx => hb x ⟨hs hx.1,hx.2⟩⟩
  · rintro S V ⟨B,hB,hb⟩ ⟨D,hD,hd⟩
    refine ⟨max B D,le_max_of_le_left hB,fun x hx => ?_⟩
    rcases hx.1 with h|h
    · exact (hb x ⟨h,hx.2⟩).trans (le_max_left _ _)
    · exact (hd x ⟨h,hx.2⟩).trans (le_max_right _ _)
  · intro z hz
    obtain ⟨l,C,hu,hw⟩ := hK hz
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (C.isOpen.mem_nhds hu)
    exact ⟨closedBall z r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr),
      on_cover C hδ hw (isCompact_closedBall _ _) hs v⟩

end Curvature.Parabolic.Continuation.Parameters.Join
