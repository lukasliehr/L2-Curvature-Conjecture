import Curvature.WaveAtlas.Cover.Centers
import Curvature.WaveAtlas.Collar.Basic

/-!
# A finite selection on the restricted end

The selected wave charts count distinct charts on their sources.
The choice is made entirely from the label geometry, before the
time width or estimates of the mixed wave collar are fixed.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Green (endCap)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N : ℕ}

structure Choice (L : Layout Y r R N) (R' : ℝ) where
  chosen : Finset (Index r R N)
  distinct : ∀ i ∈ chosen, ∀ j ∈ chosen, (L.chart i).EqOnSource (L.chart j) → i = j
  cores : ∀ i, ∃ j ∈ chosen, (L.chart j).EqOnSource (L.φ i)
  centers : ∀ p : Center r R, Sum.inr p ∈ chosen →
    L.Fresh p ∧ R+5*r/2 ≤ ‖p.val‖ ∧ ‖p.val‖ ≤ 3*R'
  cover : L.endPatch (3*R') ∪ (⋃ i ∈ chosen, L.inner i) = univ

namespace Choice

variable {L : Layout Y r R N} (C : Choice L H) {Λ M a : ℝ}

def parameters (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (ha : a ∈ Ioc (0:ℝ) 1) (hH : R+2 ≤ H) :
    CollarParameters :=
  ⟨r,R,N,C.chosen.card,Λ,M,a,H,L.r_mem,L.R_ge,hΛ,hM,ha,hH⟩

def selection (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (ha : a ∈ Ioc (0:ℝ) 1) (hH : R+2 ≤ H) : Selection (C.parameters hΛ hM ha hH) L where
  chosen := C.chosen
  card := rfl
  distinct := C.distinct
  cores := C.cores
  centers z hz := .inr ((C.centers z hz).2.2.trans
    (le_add_of_nonneg_right (by change 0 ≤ 2*r; linarith [L.r_mem.1])))
  cover := C.cover

end Choice

theorem Layout.choose_charts (L : Layout Y r R N) (R' : ℝ) :
    Nonempty (Choice L R') := by
  obtain ⟨T,ht,hb,hc⟩ := L.finite_band (3*R')
  obtain ⟨W,hw,hi,he⟩ := distinct_selection L.chart T
  refine ⟨⟨W,hi,fun i => he _ (ht i),fun p hp => hb p (hw hp),?_⟩⟩
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ L.endPatch (3*R')
  · exact .inl hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hc hx)
  obtain ⟨j,hj,hij⟩ := he i hi
  exact .inr (mem_iUnion₂.mpr ⟨j,hj,(Layout.inner_eq_of_agree hij r).symm.le hx'⟩)

end Curvature.WaveAtlas
