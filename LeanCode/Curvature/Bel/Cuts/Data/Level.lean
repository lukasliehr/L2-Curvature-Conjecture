import Curvature.Bel.Cuts.Data.Basic
import Curvature.Bel.LevelCoordinate
import Curvature.Einstein.Spacetime

/-!
# Regular zero sets and their ambient coordinates

For `st:fd021-1:cut-data`, a defining function needs smoothness only
on the given open neighbourhood of its zero set. The linear map to
Euclidean space fixes the actual inner product, independently of the
norm used for differentiating a product of coordinate spaces.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel.Cuts

open Sobolev (Domain)

/-- A regular hypersurface cut out by one defining function. -/
structure Level (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  euclidean : V ≃L[ℝ] Domain (n+1)
  U : Set V
  W : Set V
  f : V → ℝ
  openW : IsOpen W
  sub : W ⊆ U
  zeros : {x ∈ U | f x = 0} ⊆ W
  smooth : ContDiffOn ℝ ∞ f W
  regular : ∀ x ∈ U, f x = 0 → fderiv ℝ f x ≠ 0

namespace Level
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Level n V)

def Z : Set V := {x ∈ L.U | L.f x = 0}

structure Param (L : Level n V) where
  e : OpenPartialHomeomorph (ℝ × Domain n) V
  ε : ℝ
  Y : Set (Domain n)
  pos : 0 < ε
  openY : IsOpen Y
  source : e.source = Ioo (-ε) ε ×ˢ Y
  target : e.target ⊆ L.U
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  level : ∀ z ∈ e.source, L.f (e z) = z.1

theorem param_at {x : V} (hx : x ∈ L.Z) :
    ∃ C : L.Param, x ∈ C.e.target ∧ C.e.target ⊆ L.W := by
  let A := (fderiv ℝ L.f x).comp L.euclidean.symm.toContinuousLinearMap
  have hn : A ≠ 0 := by
    intro hz
    apply L.regular x hx.1 hx.2
    ext1 u
    obtain ⟨v,rfl⟩ := L.euclidean.symm.surjective u
    exact DFunLike.congr_fun hz v
  obtain ⟨i,hi⟩ := LevelCoordinate.nonzero_axis hn
  let e := (LevelCoordinate.insert i).trans L.euclidean.symm
  have h₀ : fderiv ℝ L.f x (e (1,0)) ≠ 0 := by
    change fderiv ℝ L.f x (L.euclidean.symm (LevelCoordinate.insert i (1,0))) ≠ 0
    rw [LevelCoordinate.insert_axis]
    exact hi
  obtain ⟨D,_⟩ := LevelCoordinate.split e L.openW (L.zeros hx) L.smooth h₀
  let ε := min (-D.a) D.b
  have ht : (0:ℝ) ∈ Ioo D.a D.b := hx.2 ▸ D.time_mem
  have hε : 0 < ε := lt_min (neg_pos.mpr ht.1) ht.2
  let O := Ioo (-ε) ε ×ˢ D.Y
  have ho : IsOpen O := isOpen_Ioo.prod D.openY
  have hO : O ⊆ D.e.target := by
    rw [D.target]
    exact prod_mono (Ioo_subset_Ioo (by unfold ε; linarith [min_le_left (-D.a) D.b])
      (min_le_right _ _)) Subset.rfl
  let χ := D.e.symm.restrOpen O ho
  have hs : χ.source = O := inter_eq_right.mpr hO
  have hsub : χ.target ⊆ L.W := fun _ hz => D.sub hz.1
  refine ⟨⟨χ,ε,D.Y,hε,D.openY,hs,hsub.trans L.sub,
    (contMDiffOn_iff_contDiffOn.mp D.inverse).mono inter_subset_left,
    (contMDiffOn_iff_contDiffOn.mp D.smooth).mono inter_subset_left,?_⟩,?_,hsub⟩
  · intro z hz
    exact (D.first _ (D.e.map_target hz.1)).symm.trans
      (congrArg Prod.fst (D.e.right_inv hz.1))
  · refine ⟨D.mem,?_,(D.target.le (D.e.map_source D.mem)).2⟩
    change (D.e x).1 ∈ Ioo (-ε) ε
    rw [D.first _ D.mem,hx.2]
    exact ⟨neg_neg_of_pos hε,hε⟩

namespace Param

variable {L} (C : L.Param) {y : Domain n} {x : V}

def X (y : Domain n) : V := C.e (0,y)

def free (x : V) : Domain n := (C.e.symm x).2

theorem zero_mem (hy : y ∈ C.Y) : ((0:ℝ),y) ∈ C.e.source :=
  C.source.ge ⟨⟨neg_neg_of_pos C.pos,C.pos⟩,hy⟩

theorem X_mem (hy : y ∈ C.Y) : C.X y ∈ C.e.target := C.e.map_source (C.zero_mem hy)

theorem X_level (hy : y ∈ C.Y) : C.X y ∈ L.Z :=
  ⟨C.target (C.X_mem hy),C.level _ (C.zero_mem hy)⟩

theorem X_smooth : ContDiffOn ℝ ∞ C.X C.Y :=
  C.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => C.zero_mem hy)

theorem free_mem (hx : x ∈ C.e.target) : C.free x ∈ C.Y :=
  (C.source.le (C.e.map_target hx)).2

theorem free_smooth : ContDiffOn ℝ ∞ C.free C.e.target := C.inverse.snd

theorem left (hx : x ∈ C.e.target) (hz : L.f x = 0) : C.X (C.free x) = x := by
  have he := C.level _ (C.e.map_target hx)
  rw [C.e.right_inv hx,hz] at he
  rw [X,free,he,Prod.mk.eta,C.e.right_inv hx]

theorem right (hy : y ∈ C.Y) : C.free (C.X y) = y :=
  congrArg Prod.snd (C.e.left_inv (C.zero_mem hy))

end Param
end Level

variable {ι : Type*} [Fintype ι] (d : Data ι) (i : ι)

def Data.level : Level 3 ChartPoint where
  euclidean := Einstein.spacetime
  U := d.U
  W := d.W i
  f := d.f i
  openW := d.openW i
  sub := d.sub i
  zeros := d.Z_sub i
  smooth := d.smooth i
  regular := d.regular i

abbrev FaceChart := (d.level i).Param

theorem Data.face_chart {x : ChartPoint} (hx : x ∈ d.Z i) :
    ∃ C : FaceChart d i, x ∈ C.e.target ∧ C.e.target ⊆ d.W i :=
  (d.level i).param_at hx

end Curvature.Bel.Cuts
