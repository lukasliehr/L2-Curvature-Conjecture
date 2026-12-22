import Curvature.Optical.CutLevel

/-!
# An adapted slice chart and its smooth spacetime extension

For `st:ff098-1:restriction`, choose the spatial chart on the
distinguished slice first. In these coordinates the slice function
u = −U is exactly the first spatial coordinate there. Consequently
the remaining two coordinates need no adjustment, even at a cap.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas CutAmbient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)

namespace CutLevel

/-- An adapted spatial chart on the slice at time t and an ambient
representative in this same chart. -/
structure Patch (C : CutLevel E M) (t : ℝ) (A : C.ChartAt) (D : Box E) : Prop where
  time : t ∈ D.J
  target : D.Y ⊆ A.chart.target
  phase : ∀ x ∈ D.Y, -D.U (t,x) = (C.split x).1
  metric : ∀ x ∈ D.Y, D.h (t,x) = coefficients A.chart C.h x

variable (C : CutLevel E M) (t v : ℝ)

def insert (y : Plane) : ℝ × E := (t,C.split.symm (v,y))

def vertical : Plane →L[ℝ] (ℝ × E) :=
  (spaceL E).comp (C.split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Plane))

def free (z : ℝ × E) : Plane := (C.split z.2).2

theorem vertical_apply (u : Plane) : C.vertical u = (0,C.split.symm (0,u)) := rfl

theorem insert_smooth : ContDiff ℝ ∞ (C.insert t v) :=
  contDiff_const.prodMk (C.split.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))

theorem has_insert (y : Plane) : HasFDerivAt (C.insert t v) C.vertical y := by
  let L : Plane →L[ℝ] E :=
    C.split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have he : HasFDerivAt (fun w : Plane => C.split.symm (v,w)) L y :=
    C.split.symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_const v y).prodMk (hasFDerivAt_id y))
  exact (hasFDerivAt_const t y).prodMk he

theorem free_smooth : ContDiff ℝ ∞ C.free :=
  (C.split.contDiff.comp contDiff_snd).snd

theorem free_insert (y : Plane) : C.free (C.insert t v y) = y := by
  simp [free,insert]

def cutChart (A : C.ChartAt) (p : C.level v) : OpenPartialHomeomorph (C.level v) Plane :=
  (A.slice v).coordinates p

theorem cutAtlas (A : C.ChartAt) (p : C.level v) :
    letI := (C.embedded v).charted
    C.cutChart v A p ∈ maximalAtlas 𝓘(ℝ,Plane) ∞ (C.level v) :=
  A.slice_atlas (C.embedded v) p

theorem insert_chart (A : C.ChartAt) (p : C.level v) (hx : p.val ∈ A.chart.source) :
    C.insert t v (C.cutChart v A p p) = (t,A.chart p.val) :=
  Prod.ext rfl ((A.slice v).insert_project p.property hx)

theorem slice_inclusion (A : C.ChartAt) (p : C.level v) (hx : p.val ∈ A.chart.source)
    (u : C.tangent p) :
    letI := (C.embedded v).charted
    (0,differential A.smooth hx (C.inclusion p u)) =
      C.vertical (differential (C.cutAtlas v A p) hx u) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  let L := differential (C.cutAtlas v A p) hx
  obtain ⟨w,rfl⟩ := L.symm.surjective u
  change (0,differential A.smooth hx (mfderiv 𝓘(ℝ,Plane) S
    (Subtype.val : C.level v → M) p (L.symm w))) = C.vertical (L (L.symm w))
  rw [L.apply_symm_apply]
  have h := A.slice_vectors (C.embedded v) p hx w
  rw [show mfderiv 𝓘(ℝ,Plane) S (Subtype.val : C.level v → M) p (L.symm w) = _ from h,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

end CutLevel

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (t : I) {v : ℝ}

theorem cut_patch (p : (f.cutLevel t).level v) :
    ∃ (A : (f.cutLevel t).ChartAt) (D : Box E),
      p.val ∈ A.chart.source ∧ A.chart p.val ∈ D.Y ∧
      f.InBox t A.chart D ∧ (f.cutLevel t).Patch t A D := by
  let C := f.cutLevel t
  obtain ⟨A,hx⟩ := C.adapted p.property.1
  obtain ⟨D,hz,hD⟩ := f.ambient_box A.smooth (p := (t,p.val)) p.property.1 hx
  have ht : (t:ℝ) ∈ D.J := hz.1
  have hy : D.Y ⊆ A.chart.target := fun y h => (hD.target (show ((t:ℝ),y) ∈ D.W from ⟨ht,h⟩)).1.2
  refine ⟨A,D,hx,hz.2,hD,ht,hy,?_,?_⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := A.chart.surjOn (hy h)
    have hq : (t,x) ∈ (box t A.chart).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
    rw [hD.phase,Function.comp_apply,← box_apply t A.chart (t,x),
      (box t A.chart).left_inv hq,A.coordinates x hx]
    rfl
  · intro y _
    rw [hD.spatial]
    rfl

end Negative

namespace ClosedData

variable {a c t v : ℝ} (d : ClosedData a c E M) (ht : t ∈ Icc a c)

theorem cut_patch (p : (d.cutLevel ht).level v) :
    ∃ (A : (d.cutLevel ht).ChartAt) (D : Box E),
      p.val ∈ A.chart.source ∧ A.chart p.val ∈ D.Y ∧
      d.InBox A.chart D ∧ (d.cutLevel ht).Patch t A D := by
  let C := d.cutLevel ht
  obtain ⟨A,hx⟩ := C.adapted p.property.1
  obtain ⟨D,hz,hD⟩ := d.ambient_box A.smooth (d.cut_mem ht p) hx
  have ht' : t ∈ D.J := hz.1
  have hy : D.Y ⊆ A.chart.target := fun y h => (hD.target (t,y) ⟨ht',h⟩).1
  refine ⟨A,D,hx,hz.2,hD,ht',hy,?_,?_⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := A.chart.surjOn (hy h)
    rw [hD.phase (show (t,A.chart x) ∈ cylinder a c E ∩ D.W from ⟨mem ht,ht',h⟩),
      scalar,A.chart.left_inv hx,A.coordinates x hx]
    rfl
  · intro y h
    exact hD.spatial ⟨mem ht,ht',h⟩

end ClosedData
end Curvature.Optical
