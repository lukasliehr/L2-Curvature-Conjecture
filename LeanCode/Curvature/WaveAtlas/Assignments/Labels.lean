import Curvature.WaveAtlas.Cover

/-!
# Assigning original wave labels on the enlarged layout

Definition `st:fd203-3:charts`. Priority is given to the distinct
original chart indices. All other balls must be old end translates
or translates of the restricted end. In either case their center is
recovered from the label that maps to zero. Values outside chart
domains have no effect on the assignment.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}

structure Assignments (L : Layout Y r R N) (E : Layout Y r H N₁) where
  enlarged : Enlargement L E
  no_original : ∀ i p, ¬ (L.φ i).EqOnSource (E.translated p)
  chosen : Finset (Index r H N₁)
  distinct : ∀ i ∈ chosen, ∀ j ∈ chosen, (E.chart i).EqOnSource (E.chart j) → i = j
  cores : ∀ i, ∃ j ∈ chosen, (E.chart j).EqOnSource (E.φ i)

namespace Assignments

def ofChoice [IsManifold S ∞ Y] (B : Band L H) (C : Choice B.layout (H+6)) :
    Assignments L B.layout := ⟨B.enlarged,B.no_original,C.chosen,C.distinct,C.cores⟩

variable (D : Assignments L E)

abbrev Label (_D : Assignments L E) := Option (Index r H N₁)

def ψ : D.Label → OpenPartialHomeomorph Y X
  | none => E.Φ
  | some i => E.chart i

def Original (_D : Assignments L E) (k : Index r H N₁) := ∃ i : ↥L.representatives,
  (L.φ i.val).EqOnSource (E.chart k)

open Classical in
def patch : D.Label → L.Patches
  | none => none
  | some k => if h : D.Original k then some h.choose else none

open Classical in
def center : D.Label → X
  | none => 0
  | some k => if D.Original k then 0 else L.Φ ((E.chart k).symm 0)

def extent : D.Label → Weighted.Region
  | none => exterior (H+6)
  | some _ => Weighted.ball (5*r/4)

def domain (k : D.Label) := (D.ψ k).source ∩ D.ψ k ⁻¹' (D.extent k : Set X)

theorem origin (E : Layout Y r H N₁) (k : Index r H N₁) : (0:X) ∈ (E.chart k).target := by
  rw [E.chart_target]
  exact mem_ball_self (by linarith [E.r_mem.1])

omit [ChartedSpace X Y] in
theorem agree_pair {c d e : OpenPartialHomeomorph Y X}
    (hc : c.EqOnSource e) (hd : d.EqOnSource e) : c.EqOnSource d :=
  ⟨hc.1.trans hd.1.symm,fun _ hx =>
    (hc.2 hx).trans (hd.2 (hd.1.symm.le (hc.1.le hx))).symm⟩

omit [ChartedSpace X Y] in
theorem agree_symm {c d : OpenPartialHomeomorph Y X} (he : c.EqOnSource d) :
    d.EqOnSource c := ⟨he.1.symm,fun _ hx => (he.2 (he.1.symm.le hx)).symm⟩

theorem original {k : Index r H N₁} {i : ↥L.representatives}
    (hi : (L.φ i.val).EqOnSource (E.chart k)) :
    D.patch (some k) = some i ∧ D.center (some k) = 0 := by
  classical
  have hh : D.Original k := ⟨i,hi⟩
  rw [patch,dif_pos hh,center,if_pos hh]
  exact ⟨congrArg some (L.distinct _ _ (agree_pair hh.choose_spec hi)),rfl⟩

theorem not_original (p : Center r H) : ¬ D.Original (.inr p) := by
  rintro ⟨i,hi⟩
  exact D.no_original i.val p hi

theorem restricted_center (p : Center r H) :
    D.patch (some (.inr p)) = none ∧ D.center (some (.inr p)) = p.val := by
  classical
  rw [patch,dif_neg (D.not_original p),center,if_neg (D.not_original p)]
  have he : p.val ∈ E.Φ.target := by
    rw [E.end_target]
    exact lt_of_lt_of_le (by linarith [E.r_mem.1] : H < H+2*r) p.property
  refine ⟨rfl,?_⟩
  change L.Φ (E.Φ.symm ((0:X)+p.val)) = p.val
  rw [zero_add,← D.enlarged.same (E.Φ.map_target he),E.Φ.right_inv he]

theorem extra_center {j : Fin N₁} (hj : ¬ D.Original (.inl j))
    {p : Center r R} (hp : (E.φ j).EqOnSource (L.translated p)) :
    D.patch (some (.inl j)) = none ∧ D.center (some (.inl j)) = p.val := by
  classical
  rw [patch,dif_neg hj,center,if_neg hj]
  have ht : p.val ∈ L.Φ.target := by
    rw [L.end_target]
    exact lt_of_lt_of_le (by linarith [L.r_mem.1] : R < R+2*r) p.property
  refine ⟨rfl,?_⟩
  change L.Φ ((E.φ j).symm 0) = p.val
  rw [hp.symm_eqOn_target (origin E (.inl j))]
  change L.Φ (L.Φ.symm ((0:X)+p.val)) = p.val
  rw [zero_add,L.Φ.right_inv ht]

theorem consistent {i j : Index r H N₁} (h : (E.chart i).EqOnSource (E.chart j)) :
    D.patch (some i) = D.patch (some j) ∧ D.center (some i) = D.center (some j) := by
  classical
  by_cases hi : D.Original i
  · obtain ⟨m,hm⟩ := hi
    have hh := D.original hm
    have hk := D.original (agree_pair hm (agree_symm h))
    exact ⟨hh.1.trans hk.1.symm,hh.2.trans hk.2.symm⟩
  have hj : ¬ D.Original j := by
    rintro ⟨m,hm⟩
    exact hi ⟨m,agree_pair hm h⟩
  rw [patch,patch,dif_neg hi,dif_neg hj,center,center,if_neg hi,if_neg hj,
    h.symm_eqOn_target (origin E i)]
  exact ⟨rfl,rfl⟩

theorem inner_subset (i : Index r H N₁) : E.inner i ⊆ D.domain (some i) := by
  intro x hx
  exact ⟨hx.1,lt_trans (mem_ball_zero_iff.mp hx.2) (by linarith [E.r_mem.1] : r < 5*r/4)⟩

theorem target (k : D.Label) : (D.extent k : Set X) ⊆ (D.ψ k).target := by
  cases k with
  | none =>
    rw [ψ,E.end_target]
    exact fun _ hx => lt_trans (by linarith : H < H+6) hx
  | some i =>
    rw [ψ,E.chart_target]
    exact fun x hx => mem_ball_zero_iff.mpr (lt_trans (show ‖x‖ < 5*r/4 from hx)
      (by linarith [E.r_mem.1]))

theorem domain_open (k : D.Label) : IsOpen (D.domain k) :=
  (D.ψ k).isOpen_inter_preimage (D.extent k).isOpen

end Assignments
end Curvature.WaveAtlas
