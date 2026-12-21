import Curvature.Graph.Labels.Basic

/-!
# First-available chart selection

The injection into ℕ specifies any ordering of the fixed finite
working cover. Its Borel pieces are independent of every metric
and of all the scalar inputs, including their representatives.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

def available (i : Index S) : Set Y :=
  (label S i).source ∩ label S i ⁻¹' (working S i : Set X)

theorem available_open (i : Index S) : IsOpen (available S i) :=
  (label S i).isOpen_inter_preimage (working S i).isOpen

theorem available_symm (i : Index S) {x : X} (hx : x ∈ working S i) :
    (label S i).symm x ∈ available S i := by
  have ht := working_target S i hx
  exact ⟨(label S i).map_target ht,by rwa [mem_preimage,(label S i).right_inv ht]⟩

def enumeration : Index S ↪ ℕ :=
  (Fintype.equivFin (Index S)).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

variable (rank : Index S ↪ ℕ)

theorem first_exists (y : Y) :
    ∃ i, y ∈ available S i ∧ ∀ j, y ∈ available S j → rank i ≤ rank j := by
  classical
  let t := Finset.univ.filter (fun i => y ∈ available S i)
  have he (i) : i ∈ t ↔ y ∈ available S i := by simp [t]
  have hx : y ∈ ⋃ i, available S i := by
    rw [show (⋃ i, available S i) = univ from cover S]
    exact mem_univ y
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi,hm⟩ := t.exists_min_image rank ⟨j,(he j).mpr hj⟩
  exact ⟨i,(he i).mp hi,fun k h => hm k ((he k).mpr h)⟩

def first (y : Y) := (first_exists S rank y).choose

theorem first_mem (y : Y) : y ∈ available S (first S rank y) :=
  (first_exists S rank y).choose_spec.1

theorem first_le {i : Index S} {y : Y} (hy : y ∈ available S i) :
    rank (first S rank y) ≤ rank i := (first_exists S rank y).choose_spec.2 i hy

def piece (i : Index S) := {y : Y | first S rank y = i}

theorem piece_sub (i : Index S) : piece S rank i ⊆ available S i := by
  rintro y (h : first S rank y = i)
  rw [← h]
  exact first_mem S rank y

theorem piece_eq (i : Index S) :
    piece S rank i = available S i \ ⋃ j, ⋃ (_ : rank j < rank i), available S j := by
  ext y
  constructor
  · intro hy
    refine ⟨piece_sub S rank i hy,?_⟩
    rintro hh
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hh
    have hh := first_le S rank h
    rw [show first S rank y = i from hy] at hh
    exact hj.not_ge hh
  · rintro ⟨hy,h⟩
    apply rank.injective
    refine le_antisymm (first_le S rank hy) (not_lt.mp fun ht => ?_)
    exact h (mem_iUnion₂.mpr ⟨_,ht,first_mem S rank y⟩)

/-- The linear map on actual functions before descending to classes. -/
def transfer : (Index S → X → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun q y := q (first S rank y) (label S (first S rank y) y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transfer_apply (q : Index S → X → ℝ) (y : Y) :
    transfer S rank q y = q (first S rank y) (label S (first S rank y) y) := rfl

theorem transfer_piece (q : Index S → X → ℝ) {y : Y} {i : Index S} (hy : y ∈ piece S rank i) :
    transfer S rank q y = q i (label S i y) := by
  rw [transfer_apply,show first S rank y = i from hy]

theorem piece_cover : ⋃ i, piece S rank i = univ :=
  iUnion_eq_univ_iff.mpr fun y => ⟨first S rank y,rfl⟩

variable [MeasurableSpace Y] [BorelSpace Y]

theorem piece_measurable (i : Index S) : MeasurableSet (piece S rank i) := by
  rw [piece_eq]
  exact (available_open S i).measurableSet.diff
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => available_open S j).measurableSet

end Curvature.Graph.Labels
