import Curvature.Connection.Buffer.Substitution
import Curvature.Connection.Buffer.Window

/-!
# Open ranges and one-sided time paths

Lemma 39.7 (`st:fm042-1:coordinate-calculus`). A common compact
subset of the open domain contains all nearby range closures. A
single smooth compactly supported extension therefore computes
the substitution throughout a neighbourhood of the given input.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer.Cb

open Weighted (X)

variable {r : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} {P : V → W}

def domain (r : ℕ) (U : Set V) : Set (Cb r V) := {u | closure (range (field u)) ⊆ U}

/-- The values away from the specified range domain are immaterial. -/
def substitute (P : V → W) (u : Cb r V) : Cb r W := by
  classical
  exact if h : ∃ v : Cb r W, field v = P ∘ field u then h.choose else 0

theorem substitute_of_eq {u : Cb r V} {v : Cb r W} (h : field v = P ∘ field u) :
    substitute P u = v := by
  classical
  have he : ∃ v : Cb r W, field v = P ∘ field u := ⟨v,h⟩
  rw [substitute,dif_pos he]
  exact ext (he.choose_spec.trans h.symm)

variable [FiniteDimensional ℝ V]

theorem nearby (ho : IsOpen U) {u : Cb r V} (hu : u ∈ domain r U) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ v in 𝓝 u, closure (range (field v)) ⊆ K := by
  let L := closure (range (field u))
  have hl : IsCompact L := (u.val (zero r)).isBounded_range.isCompact_closure
  obtain ⟨δ,hδ,hd⟩ := hl.exists_cthickening_subset_open ho hu
  refine ⟨cthickening δ L,hl.cthickening,hd,?_⟩
  filter_upwards [ball_mem_nhds u hδ] with v hv
  refine closure_minimal ?_ isClosed_cthickening
  rintro _ ⟨x,rfl⟩
  apply mem_cthickening_of_dist_le _ (field u x) δ L (subset_closure (mem_range_self x))
  rw [dist_eq_norm]
  exact (norm_le (v-u) x).trans (by simpa only [mem_ball,dist_eq_norm] using
    (le_of_lt (show dist v u < δ from hv)))

theorem domain_open (r : ℕ) (ho : IsOpen U) : IsOpen (domain r U) := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  obtain ⟨K,_,hk,h⟩ := nearby ho hu
  exact h.mono fun _ hv => hv.trans hk

variable [FiniteDimensional ℝ W]

theorem local_substitution (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U)
    {u : Cb r V} (hu : u ∈ domain r U) :
    ∃ S : Cb r V → Cb r W, ContDiff ℝ ∞ S ∧
      ∀ᶠ v in 𝓝 u, substitute P v = S v ∧ field (S v) = P ∘ field v := by
  letI := FiniteDimensional.complete ℝ W
  obtain ⟨K,hK,hk,h⟩ := nearby ho hu
  obtain ⟨F,hF,hc,he,_⟩ := Einstein.Reduction.smooth_extension hK ho hk hp
  obtain ⟨S,hs,hS⟩ := compact_substitution r hF hc
  refine ⟨S,hs,?_⟩
  filter_upwards [h] with v hv
  have h' : field (S v) = P ∘ field v :=
    (hS v).trans (funext fun x => he.self_of_nhdsSet (hv (subset_closure (mem_range_self x))))
  exact ⟨substitute_of_eq h',h'⟩

theorem substitute_field (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U)
    {u : Cb r V} (hu : u ∈ domain r U) : field (substitute P u) = P ∘ field u := by
  obtain ⟨S,_,he⟩ := local_substitution ho hp hu
  rw [he.self_of_nhds.1,he.self_of_nhds.2]

theorem substitute_smooth (r : ℕ) (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U) :
    ContDiffOn ℝ ∞ (substitute P) (domain r U) := by
  intro u hu
  obtain ⟨S,hs,he⟩ := local_substitution ho hp hu
  exact (hs.contDiffAt.congr_of_eventuallyEq (he.mono fun _ hv => hv.1)).contDiffWithinAt

theorem substitute_path (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U)
    {a b : ℝ} {k : ℕ∞} {y : ℝ → Cb r V} (hy : Path a b k y)
    (hu : ∀ t ∈ Icc a b, closure (range (field (y t))) ⊆ U) :
    Path a b k (substitute P ∘ y) :=
  hy.comp (substitute_smooth r ho hp) (fun _ ht => hu _ ht)

end Curvature.Connection.Buffer.Cb
