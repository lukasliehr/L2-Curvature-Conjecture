import Curvature.Bel.Phase.Level

/-!
# Product patches through the terminal slice

Lemma 19.39 (`st:fd021-1:phase`). Eliminate one spatial coordinate.
The two remaining coordinates use the same order on every time slice
of the patch. The terminal restriction therefore acts only on time.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

abbrev Plane := Sobolev.Domain 2
abbrev Param := ℝ × Plane

def split : Param ≃L[ℝ] ChartSpace := LevelCoordinate.insert (0 : Spatial)

variable {R : Region} (P : Phase R) (v : ℝ)

/-- The chart maps (phase difference, time, free spatial coordinates)
to the original ambient chart. -/
structure Patch where
  i : Spatial
  e : OpenPartialHomeomorph (ℝ × Param) ChartPoint
  ε : ℝ
  Y : Set Param
  pos : 0 < ε
  openY : IsOpen Y
  source : e.source = Ioo (-ε) ε ×ˢ Y
  target : e.target ⊆ P.domain
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  coordinates : ∀ z ∈ e.target,
    e.symm z = (P.defining v z, ((LevelCoordinate.insertSpatial i).symm z).2)

theorem patch_at {p : ChartPoint} (hp : p ∈ (P.ambient v).Z) :
    ∃ C : Patch P v, p ∈ C.e.target := by
  obtain ⟨i,hi⟩ := LevelCoordinate.nonzero_axis hp.1.2
  have hn : fderiv ℝ (P.defining v) p (0,Sobolev.axis i) ≠ 0 := by
    rw [P.defining_deriv v hp.1]
    exact hi
  obtain ⟨C,hC,_⟩ := LevelCoordinate.spatial P.domain_open hp.1 (P.defining_smooth v) hn
  let ε := min (-C.a) C.b
  have h₀ : (0:ℝ) ∈ Ioo C.a C.b := hp.2 ▸ C.time_mem
  have ht : 0 < ε := lt_min (neg_pos.mpr h₀.1) h₀.2
  let A := Ioo (-ε) ε ×ˢ C.Y
  have ha : IsOpen A := isOpen_Ioo.prod C.openY
  have hs : A ⊆ C.e.target := by
    rw [C.target]
    exact prod_mono (Ioo_subset_Ioo (by unfold ε; linarith [min_le_left (-C.a) C.b])
      (min_le_right _ _)) Subset.rfl
  let e := C.e.symm.restrOpen A ha
  have he : e.source = A := inter_eq_right.mpr hs
  refine ⟨⟨i,e,ε,C.Y,ht,C.openY,he,(fun _ hx => C.sub hx.1),
    (contMDiffOn_iff_contDiffOn.mp C.inverse).mono inter_subset_left,
    (contMDiffOn_iff_contDiffOn.mp C.smooth).mono inter_subset_left,?_⟩,?_⟩
  · intro z hz
    exact Prod.ext (C.first z hz.1) (Prod.ext (hC z hz.1).1
      (by ext j; exact (hC z hz.1).2 j))
  · refine ⟨C.mem,?_,(C.target.le (C.e.map_source C.mem)).2⟩
    change (C.e p).1 ∈ Ioo (-ε) ε
    rw [C.first _ C.mem]
    rw [show P.defining v p = 0 from hp.2]
    exact ⟨neg_neg_of_pos ht,ht⟩

namespace Patch
variable {P v} (C : Patch P v)

theorem level (z) (hz : z ∈ C.e.source) : P.defining v (C.e z) = z.1 := by
  have h := C.coordinates _ (C.e.map_source hz)
  rw [C.e.left_inv hz] at h
  exact (congrArg Prod.fst h).symm

theorem time (z) (hz : z ∈ C.e.source) : (C.e z).1 = z.2.1 := by
  have h := C.coordinates _ (C.e.map_source hz)
  rw [C.e.left_inv hz] at h
  exact (congrArg (fun y : ℝ × Param => y.2.1) h).symm

theorem zero_mem {y : Param} (hy : y ∈ C.Y) : ((0:ℝ),y) ∈ C.e.source :=
  C.source.ge ⟨⟨neg_neg_of_pos C.pos,C.pos⟩,hy⟩

def X (y : Param) := C.e (0,y)

theorem X_time {y : Param} (hy : y ∈ C.Y) : (C.X y).1 = y.1 := C.time _ (C.zero_mem hy)

theorem X_smooth : ContDiffOn ℝ ∞ C.X C.Y :=
  C.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => C.zero_mem hy

theorem X_level {y : Param} (hy : y ∈ C.Y) : C.X y ∈ (P.ambient v).Z :=
  ⟨C.target (C.e.map_source (C.zero_mem hy)),C.level _ (C.zero_mem hy)⟩

theorem X_allowed {y : Param} (hy : y ∈ C.Y) :
    C.X y ∈ R.O ↔ (R.relative = true → y.1 ≤ R.final) := by
  rw [Region.Shape.O,mem_inter_iff,and_iff_right (C.X_level hy).1.1]
  change (R.relative = true → (C.X y).1 ≤ R.final) ↔ _
  rw [C.X_time hy]

theorem image_level :
    C.X '' {y ∈ C.Y | R.relative = true → y.1 ≤ R.final} = P.level v ∩ C.e.target := by
  rw [P.level_eq]
  ext p
  constructor
  · rintro ⟨y,⟨hy,ha⟩,rfl⟩
    exact ⟨⟨C.X_level hy,(C.X_allowed hy).mpr ha⟩,C.e.map_source (C.zero_mem hy)⟩
  · rintro ⟨⟨hz,ho⟩,hp⟩
    have hy := (C.source.le (C.e.map_target hp)).2
    have he : (C.e.symm p).1 = 0 :=
      (congrArg Prod.fst (C.coordinates p hp)).trans hz.2
    have hX : C.X (C.e.symm p).2 = p := by
      rw [X,← he,Prod.mk.eta,C.e.right_inv hp]
    exact ⟨_,⟨hy,(C.X_allowed hy).mp (hX.symm ▸ ho)⟩,hX⟩

end Patch
end Curvature.Bel.Phase
