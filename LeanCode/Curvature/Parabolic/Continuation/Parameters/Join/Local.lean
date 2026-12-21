import Curvature.Parabolic.Continuation.Parameters.Join.Common

/-!
# Open sets of parameters admitting a given extension width

For `sc:paracont:parameters` keep the union of all available
neighbourhoods whose half-step covers two added widths. Compact
induction supplies one strictly positive width even for the empty
compact set.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Parameters.Join
open Sobolev (Domain Hs)
open Graph (Plane)
open Pointwise (Point strip)
open Windows (Window Cover)
variable {d : ℕ} {p : Parameters d} {l : p.Λ} {δ s : ℝ} {K : Set (Domain d)}

def region (p : Parameters d) (δ : ℝ) : Set (Domain d) :=
  {z | ∃ l : p.Λ, ∃ C : Cover p l, z ∈ C.U ∧ 4*δ ≤ C.T}

theorem region_open (p : Parameters d) (δ : ℝ) : IsOpen (region p δ) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨l,C,hz,hδ⟩
  exact mem_of_superset (C.isOpen.mem_nhds hz) fun _ hx => ⟨l,C,hx,hδ⟩

theorem subset (p : Parameters d) (δ : ℝ) : region p δ ⊆ p.Λ := by
  rintro _ ⟨_,C,h,_⟩
  exact C.subset h

theorem antitone (p : Parameters d) : Antitone (region p) := by
  rintro a b hab z ⟨l,C,hz,hb⟩
  exact ⟨l,C,hz,le_trans (mul_le_mul_of_nonneg_left hab (by norm_num)) hb⟩

theorem positive_width (ha : ∀ l : p.Λ, Nonempty (Cover p l))
    (hk : IsCompact K) (hK : K ⊆ p.Λ) : ∃ δ > 0, K ⊆ region p δ := by
  refine hk.induction_on (p := fun S => ∃ δ > 0, S ⊆ region p δ)
    ⟨1,one_pos,empty_subset _⟩ ?_ ?_ ?_
  · rintro S V hs ⟨δ,hδ,hv⟩
    exact ⟨δ,hδ,hs.trans hv⟩
  · rintro S V ⟨a,ha,hs⟩ ⟨b,hb,hv⟩
    exact ⟨min a b,lt_min ha hb,union_subset
      (hs.trans (antitone p (min_le_left _ _))) (hv.trans (antitone p (min_le_right _ _)))⟩
  · intro z hz
    obtain ⟨C⟩ := ha ⟨z,hK hz⟩
    exact ⟨C.U,mem_nhdsWithin_of_mem_nhds (C.isOpen.mem_nhds C.centre),
      C.T/4,div_pos C.positive (by norm_num),fun _ hu => ⟨_,C,hu,by linarith⟩⟩

theorem near (C : Cover p l) (hs : s ∈ Ico p.a (p.b+C.T/2)) :
    ∃ i ≤ C.n, Icc (C.b i) (C.b i+C.T) ∈ 𝓝[Ici p.a] s := by
  obtain ⟨i,hi,hl,hr⟩ := C.cover_extended hs
  refine ⟨i,hi,?_⟩
  rcases hl with ⟨_,rfl⟩|hl
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with t ht ht'
    exact ⟨by simpa only [Cover.b,Windows.left_zero,mem_Ici] using ht,ht'.le⟩
  · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl hr)

theorem inside (C : Cover p l) (hδ : 4*δ ≤ C.T) {s : ℝ} (hs : s ∈ Icc p.a (p.b+δ)) :
    s ∈ Ico p.a (p.b+C.T/2) :=
  ⟨hs.1,hs.2.trans_lt (by linarith [C.positive])⟩

theorem smooth (p : Parameters d) (δ : ℝ) :
    ContDiffOn ℝ ∞ (value p) (strip p.a (p.b+δ) (region p δ)) := by
  intro w hw
  obtain ⟨l,C,hz,hδ⟩ := hw.1
  obtain ⟨i,hi,ht⟩ := near C (inside C hδ hw.2.1)
  have he : MapsTo (fun z : Point (Domain d) => z.2.1)
      (strip p.a (p.b+δ) (region p δ)) (Ici p.a) := fun _ h => h.2.1.1
  have hn := (continuous_snd.fst.continuousWithinAt (x := w)).tendsto_nhdsWithin he
  have hh : strip (C.b i) (C.b i+C.T) C.U ∈ 𝓝[strip p.a (p.b+δ) (region p δ)] w := by
    filter_upwards [hn ht,mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt (C.isOpen.mem_nhds hz))] with z h₁ h₂
    exact ⟨h₂,h₁,mem_univ _⟩
  have hx := mem_of_mem_nhdsWithin hw hh
  exact (((C.joint hi).congr (agrees (C.window i hi))) w hx).mono_of_mem_nhdsWithin hh

theorem original {z : Domain d} (hz : z ∈ region p δ) (hs : s ∈ p.interval) (x : Plane) :
    value p (z,s,x) = p.r ⟨z,subset p δ hz⟩ (s,x) := by
  obtain ⟨l,C,hz',_⟩ := hz
  obtain ⟨i,hi,hi',_⟩ := C.cover hs
  have hc : s ∈ Icc (C.b i) (C.b i+C.T) :=
    ⟨hi'.1,hi'.2.trans (by linarith [C.positive])⟩
  exact (value_eq (C.window i hi) hz' hc x).trans
    ((C.window i hi).agrees z hz' s hc hs x)

end Curvature.Parabolic.Continuation.Parameters.Join
