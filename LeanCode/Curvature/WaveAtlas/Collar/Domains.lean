import Curvature.WaveAtlas.Collar.Basic

/-!
# Full and restricted wave-chart domains

For `st:graph-a:setting` distinguish the three exterior radii. The
end wave map is defined on initial labels beyond R', its estimates
use wave coordinates beyond 2R', and the final finite cover uses
initial labels beyond 3R'.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open NormalFoliation (Data)
open Einstein (point spacetime)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "Q₄" => 𝓘(ℝ,Einstein.X)


namespace Collar

variable {p : CollarParameters} {D : MaximalData} (C : Collar p D)

abbrev W := Option ↥C.selection.chosen

theorem chart_count : Fintype.card C.W = p.Nstar + 1 := by
  change Fintype.card (Option ↥C.selection.chosen) = _
  rw [Fintype.card_option,Fintype.card_coe,C.selection.card]

def label : C.W → OpenPartialHomeomorph D.M X
  | none => C.L.Φ
  | some i => C.L.chart i.val

def patch : C.W → Set D.M
  | none => C.L.endPatch p.R'
  | some i => C.L.inner i.val

def chart : (i : C.W) → WaveMap C.d (C.label i) (C.patch i)
  | none => C.globalWave
  | some i => C.wave i.val

def U : C.W → Weighted.Region
  | none => exterior (3*p.R')
  | some _ => ⟨ball 0 p.r,isOpen_ball⟩

def full : C.W → Weighted.Region
  | none => exterior p.R'
  | some _ => ⟨ball 0 p.r,isOpen_ball⟩

def Y (i : C.W) := (C.chart i).Y
def Z (i : C.W) := (C.chart i).Z

def Q (s : p.interval) : C.W → Set X
  | none => exterior (2*p.R')
  | some i => (fun ξ => C.Y (some i) (s.val,ξ)) '' ball 0 p.r

theorem label_atlas (i : C.W) : C.label i ∈ maximalAtlas S ∞ D.M := by
  cases i with
  | none => exact C.L.end_atlas
  | some i => exact C.L.chart_atlas i.val

theorem patch_eq (i : C.W) :
    C.patch i = (C.label i).source ∩ C.label i ⁻¹' (C.full i : Set X) := by
  cases i <;> rfl

theorem charts_cover :
    (⋃ i : C.W, (C.label i).source ∩ C.label i ⁻¹' (C.U i : Set X)) = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  have hx : x ∈ C.L.endPatch (3*p.R') ∪ (⋃ i ∈ C.selection.chosen, C.L.inner i) :=
    C.selection.cover.symm ▸ mem_univ x
  rcases hx with hx|hx
  · exact ⟨none,hx⟩
  · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨some ⟨i,hi⟩,hx⟩

theorem U_subset (i : C.W) : (C.U i : Set X) ⊆ C.full i := by
  cases i with
  | none => exact fun _ hx => lt_trans (by linarith [p.end_pos] : p.R' < 3*p.R') hx
  | some i => exact Subset.rfl

theorem full_target (i : C.W) : (C.full i : Set X) ⊆ (C.label i).target := by
  cases i with
  | none =>
    change (exterior p.R' : Set X) ⊆ C.L.Φ.target
    rw [C.L.end_target]
    exact fun _ hx => lt_trans (by linarith [p.end_ge] : p.R < p.R') hx
  | some i =>
    change ball (0:X) p.r ⊆ (C.L.chart i.val).target
    rw [C.L.chart_target]
    exact ball_subset_ball (by linarith [p.r_mem.1])

theorem from_label (i : C.W) {ξ : X} (hξ : ξ ∈ C.full i) :
    (C.label i).symm ξ ∈ C.patch i := by
  rw [C.patch_eq]
  have ht := C.full_target i hξ
  exact ⟨(C.label i).map_target ht,by rwa [mem_preimage,(C.label i).right_inv ht]⟩

theorem Z_mem (i : C.W) (s : p.interval) {ξ : X} (hξ : ξ ∈ C.full i) :
    C.Z i (s.val,ξ) ∈ (C.chart i).target :=
  (C.chart i).Z_mem s (C.from_label i hξ)

theorem initial_Y (i : C.W) {ξ : X} (hξ : ξ ∈ C.full i) : C.Y i (0,ξ) = ξ :=
  ((C.chart i).label_apply p.origin ξ).trans
    (((C.chart i).initial _ (C.from_label i hξ)).trans ((C.label i).right_inv (C.full_target i hξ)))

theorem Q_local (s : p.interval) (i : ↥C.selection.chosen) :
    C.Q s (some i) = (fun y => (s.val,y)) ⁻¹' (C.wave i.val).e.target := by
  let χ := C.wave i.val
  let ψ := C.L.chart i.val
  ext y
  constructor
  · rintro ⟨ξ,hξ,rfl⟩
    have hm := C.Z_mem (some i) s (ξ := ξ) hξ
    exact (χ.mem_target _ _).mp hm
  · intro hy
    obtain ⟨q,hq,he⟩ := χ.e.surjOn (show (s.val,y) ∈ χ.e.target from hy)
    have ht : q.1 = s := Subtype.ext ((χ.time q hq).symm.trans (congrArg Prod.fst he))
    have hx : q.2 ∈ C.L.inner i.val := (χ.mem_source q).mp hq
    refine ⟨ψ q.2,hx.2,?_⟩
    change χ.Y (s.val,ψ q.2) = y
    rw [χ.label_apply,ψ.left_inv hx.1,← ht]
    exact congrArg Prod.snd he

theorem Q_open (s : p.interval) (i : C.W) : IsOpen (C.Q s i) := by
  cases i with
  | none => exact (exterior _).isOpen
  | some i =>
    rw [C.Q_local s i]
    exact (C.wave i.val).e.open_target.preimage (continuous_const.prodMk continuous_id)

def qRegion (s : p.interval) (i : C.W) : Weighted.Region := ⟨C.Q s i,C.Q_open s i⟩

theorem Y_mem_Q (s : p.interval) (i : C.W) {ξ : X} (hξ : ξ ∈ C.U i) :
    C.Y i (s.val,ξ) ∈ C.Q s i := by
  cases i with
  | some i => exact ⟨ξ,hξ,rfl⟩
  | none =>
    have hd := C.end_drift s (C.U_subset none hξ)
    have ht := norm_sub_le (C.globalWave.Y (s.val,ξ)) (C.globalWave.Y (s.val,ξ)-ξ)
    rw [sub_sub_cancel] at ht
    change 3*p.R' < ‖ξ‖ at hξ
    change 2*p.R' < ‖C.globalWave.Y (s.val,ξ)‖
    linarith [p.end_pos]

theorem metric_domain (s : p.interval) (i : C.W) {y : X} (hy : y ∈ C.Q s i) :
    point s.val y ∈ (C.chart i).target ∧
    (C.chart i).G (point s.val y) ∈ Einstein.canonicalSet p.Λ := by
  cases i with
  | none => exact ⟨C.end_image s hy,C.end_region s y hy⟩
  | some i =>
    rw [C.Q_local s i] at hy
    have ht := ((C.wave i.val).mem_target s.val y).mpr hy
    exact ⟨ht,C.local_region i.val ht⟩

end Collar
end Curvature.WaveAtlas
