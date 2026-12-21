import Curvature.WaveAtlas.Input.Domains
import Curvature.WaveAtlas.Notation
import Curvature.WaveAtlas.Atlas

/-!
# Distinct charts on the original labels

Definition `st:fd203-3:input`. Choose representatives for the
original core charts modulo equality on the actual source.
The end has a separate index. Restriction, derivatives and
norms use the chart domain before any zero extension.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ}

omit [ChartedSpace X Y] in
theorem distinct_selection {ι : Type*} (e : ι → OpenPartialHomeomorph Y X) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧
      (∀ i ∈ t, ∀ j ∈ t, (e i).EqOnSource (e j) → i = j) ∧
      (∀ i ∈ s, ∃ j ∈ t, (e j).EqOnSource (e i)) := by
  classical
  let f := fun i => Quotient.mk' (e i)
  have he : Set.SurjOn f (s : Set ι) (s.image f) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi,rfl⟩
  obtain ⟨t,ht,hi,hf⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ he
  refine ⟨t,ht,fun _ ha _ hb hh => hi ha hb (Quotient.sound hh),?_⟩
  intro i his
  obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp (hf.symm ▸ Finset.mem_image_of_mem f his :
    f i ∈ t.image f)
  exact ⟨j,hj,Quotient.exact hij⟩

/-- Each extension agrees on the given chart and contains its full closure. -/
structure ChartExtension (c : OpenPartialHomeomorph Y X) where
  compact : IsCompact (closure c.source)
  chart : OpenPartialHomeomorph Y X
  atlas : chart ∈ maximalAtlas S ∞ Y
  contains : closure c.source ⊆ chart.source
  agrees : EqOn chart c c.source

structure Seed (L : Layout Y r R N) (Λ : ℝ) where
  lower : 1 ≤ Λ
  extension : ∀ i, ChartExtension (L.φ i)

namespace Layout

variable (L : Layout Y r R N)

def representatives : Finset (Fin N) := (distinct_selection L.φ Finset.univ).choose

theorem distinct (i j : ↥L.representatives)
    (h : (L.φ i.val).EqOnSource (L.φ j.val)) : i = j :=
  Subtype.ext ((distinct_selection L.φ Finset.univ).choose_spec.2.1 _
    i.property _ j.property h)

theorem represents (i : Fin N) :
    ∃ j : ↥L.representatives, (L.φ j.val).EqOnSource (L.φ i) := by
  obtain ⟨j,hj,he⟩ := (distinct_selection L.φ Finset.univ).choose_spec.2.2 i (Finset.mem_univ _)
  exact ⟨⟨j,hj⟩,he⟩

abbrev Patches := Option ↥L.representatives

def θ : L.Patches → OpenPartialHomeomorph Y X
  | none => L.Φ
  | some i => L.φ i.val

def U (i : L.Patches) := (L.θ i).source ∩ L.θ i ⁻¹' (Domains.F r R i : Set X)

def P (i : L.Patches) := (L.θ i).source ∩ L.θ i ⁻¹' closure (Domains.F r R i : Set X)

theorem θ_atlas (i : L.Patches) : L.θ i ∈ maximalAtlas S ∞ Y := by
  cases i with
  | none => exact L.end_atlas
  | some j => exact L.core_atlas j

theorem θ_target (i : L.Patches) : (L.θ i).target = (Domains.D r R i : Set X) := by
  cases i with
  | none => exact L.end_target
  | some j => exact (L.core_target _).trans (ball_eq _).symm

theorem U_open (i : L.Patches) : IsOpen (L.U i) :=
  (L.θ i).continuousOn.isOpen_inter_preimage (L.θ i).open_source (Domains.F r R i).isOpen

theorem U_sub (i : L.Patches) : L.U i ⊆ L.P i := fun _ h => ⟨h.1,subset_closure h.2⟩

theorem P_target (i : L.Patches) : closure (Domains.F r R i : Set X) ⊆ (L.θ i).target :=
  (Domains.F_sub_D L.r_mem.1 R i).trans (L.θ_target i).symm.subset

theorem P_image (i : L.Patches) :
    L.P i = (L.θ i).symm '' closure (Domains.F r R i : Set X) :=
  ((L.θ i).symm_image_eq_source_inter_preimage (L.P_target i)).symm

end Layout
end Curvature.WaveAtlas
