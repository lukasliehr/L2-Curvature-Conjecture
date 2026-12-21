import Curvature.WaveAtlas.Cover.Selection

/-!
# The enlarged core list of the restricted layout

The original chart indices are retained by an injection. The extra
charts are exactly the selected old translates. All centers and
chart extensions depend only on the original geometric data.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Green (endCap)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N : ℕ} {L : Layout Y r R N}

structure Band (L : Layout Y r R N) (H : ℝ) where
  large : R+5 ≤ H
  margin : ∀ i, L.smallClosed i ⊆ endCap L.Φ H
  list : Finset (Index r R N)
  old : ∀ i, Sum.inl i ∈ list
  new : ∀ p : Center r R, Sum.inr p ∈ list →
    L.Fresh p ∧ R+5*r/2 ≤ ‖p.val‖ ∧ ‖p.val‖ ≤ H+3*r
  cover : endCap L.Φ (H+3*r) ⊆ ⋃ j ∈ list, L.inner j

namespace Band
variable (B : Band L H)

def equiv : Fin B.list.card ≃ ↥B.list := B.list.equivFin.symm

def index (i : Fin B.list.card) := (B.equiv i).val

theorem mem (i : Fin B.list.card) : B.index i ∈ B.list := (B.equiv i).property

def original (i : Fin N) : Fin B.list.card := B.equiv.symm ⟨.inl i,B.old i⟩

theorem index_original (i : Fin N) : B.index (B.original i) = .inl i := by
  rw [index,original,B.equiv.apply_symm_apply]

theorem original_injective : Function.Injective B.original := by
  intro i j h
  apply Sum.inl.inj (β := Center r R)
  rw [← B.index_original,← B.index_original,h]

theorem cover_new :
    endCap L.Φ (H+3*r) ⊆ ⋃ i, L.inner (B.index i) := by
  intro x hx
  obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (B.cover hx)
  refine mem_iUnion.mpr ⟨B.equiv.symm ⟨j,hj⟩,?_⟩
  rw [index,B.equiv.apply_symm_apply]
  exact hx'

include B in
theorem le : R ≤ H := by linarith [B.large]

variable [IsManifold S ∞ Y]

def layout : Layout Y r H B.list.card where
  r_mem := L.r_mem
  R_ge := L.R_ge.trans B.le
  K := endCap L.Φ H
  compact := L.compact_cap _
  Φ := L.restrictedEnd B.le
  end_atlas := L.restricted_atlas _
  end_source := by rw [endCap,compl_compl]; rfl
  end_target := rfl
  φ i := L.chart (B.index i)
  core_atlas _ := L.chart_atlas _
  core_target _ := L.chart_target _
  cover := by
    refine Subset.trans ?_ B.cover_new
    rintro x (hx|hx)
    · exact L.cap_mono (by linarith [L.r_mem.1]) hx
    · exact (Green.cap_mem hx.1.1).mpr hx.2.2

theorem original_chart (i : Fin N) : B.layout.φ (B.original i) = L.φ i := by
  change L.chart (B.index (B.original i)) = _
  rw [B.index_original]
  rfl

theorem enlarged : Enlargement L B.layout := by
  refine ⟨B.large,rfl,fun _ _ => rfl,fun i => ⟨B.original i,?_⟩,?_⟩
  · rw [B.original_chart]
    exact ⟨rfl,fun _ _ => rfl⟩
  · intro j
    have hm := B.mem j
    change (∃ i, (L.chart (B.index j)).EqOnSource (L.φ i)) ∨
      ∃ p : Center r R, R+5*r/2 ≤ ‖p.val‖ ∧ (L.chart (B.index j)).EqOnSource (L.translated p)
    cases e : B.index j with
    | inl i => exact .inl ⟨i,⟨rfl,fun _ _ => rfl⟩⟩
    | inr p => exact .inr ⟨p,(B.new p (e ▸ hm)).2.1,⟨rfl,fun _ _ => rfl⟩⟩

variable [T2Space Y]

def extension (old : ∀ i, ChartExtension (L.φ i)) (j : Fin B.list.card) :
    ChartExtension (B.layout.φ j) := by
  change ChartExtension (L.chart (B.index j))
  cases e : B.index j with
  | inl i => exact old i
  | inr p => exact L.translation_extension p (B.new p (e ▸ B.mem j)).2.1

end Band
end Curvature.WaveAtlas
