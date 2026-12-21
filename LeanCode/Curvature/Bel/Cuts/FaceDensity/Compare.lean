import Curvature.Bel.Cuts.FaceDensity.Natural

/-!
# Locality of the weighted face measure

For `st:fd021-1:face-density` the local determinant formula compares
levels defined by different extensions. Use a common chart at each
zero and cover only the zeros in the open set under consideration.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts.Level

open Sobolev (Domain)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L L' : Level n V) {W : Set V}

def onOpen (W : Set V) (ho : IsOpen W) (hs : W ⊆ L.U) : Level n V where
  euclidean := L.euclidean
  U := W
  W := L.W ∩ W
  f := L.f
  openW := L.openW.inter ho
  sub := inter_subset_right
  zeros := fun _ hz => ⟨L.zeros ⟨hs hz.1,hz.2⟩,hz.1⟩
  smooth := L.smooth.mono inter_subset_left
  regular := fun x hx => L.regular x (hs hx)

def Param.transfer {K : Level n V} (C : K.Param) (h : C.e.target ⊆ L.U)
    (he : EqOn K.f L.f C.e.target) : L.Param where
  e := C.e
  ε := C.ε
  Y := C.Y
  pos := C.pos
  openY := C.openY
  source := C.source
  target := h
  smooth := C.smooth
  inverse := C.inverse
  level := fun z hz => (he (C.e.map_source hz)).symm.trans (C.level z hz)

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem sigma_restrict_to_cover {O : Set V} (hW : IsOpen W) (ho : IsOpen O)
    (h : ∀ x ∈ L.Z, x ∈ W ↔ x ∈ O) : L.σ.restrict W = L.σ.restrict O := by
  have he : (Subtype.val : L.Z → V) ⁻¹' W = Subtype.val ⁻¹' O :=
    Set.ext fun x => h x.val x.property
  rw [σ,Measure.restrict_map measurable_subtype_coe hW.measurableSet,
    Measure.restrict_map measurable_subtype_coe ho.measurableSet,he]

theorem sigma_eq_on_open (hE : L.euclidean = L'.euclidean)
    (W : Set V) (hW : IsOpen W) (hl : W ⊆ L.U) (hl' : W ⊆ L'.U)
    (he : EqOn L.f L'.f W) : L.σ.restrict W = L'.σ.restrict W := by
  let K := L.onOpen W hW hl
  let C := fun x : K.Z => (K.param_at x.property).choose
  let O := fun x => (C x).e.target
  have ho : IsOpen (⋃ x, O x) := isOpen_iUnion fun x => (C x).e.open_target
  have hsub : (⋃ x, O x) ⊆ W := iUnion_subset fun x => (C x).target
  have hcover {x : V} (hx : x ∈ W) (hz : L.f x = 0) : x ∈ ⋃ z, O z :=
    mem_iUnion.mpr ⟨⟨x,hx,hz⟩,(K.param_at (show x ∈ K.Z from ⟨hx,hz⟩)).choose_spec.1⟩
  rw [L.sigma_restrict_to_cover hW ho (fun _ hx => ⟨fun h => hcover h hx.2,fun h => hsub h⟩),
    L'.sigma_restrict_to_cover hW ho (fun _ hx =>
      ⟨fun h => hcover h ((he h).trans hx.2),fun h => hsub h⟩)]
  obtain ⟨s,hs,h⟩ := isOpen_iUnion_countable O (fun x => (C x).e.open_target)
  rw [← h]
  apply (Measure.restrict_biUnion_congr hs).mpr
  intro x _
  have hx : O x ⊆ W := (C x).target
  let A := (C x).transfer L (hx.trans hl) (eqOn_refl _ _)
  let B := (C x).transfer L' (hx.trans hl') (he.mono hx)
  have heq : A.density = B.density := by
    funext y
    unfold Param.density Param.full
    rw [hE]
    rfl
  change L.σ.restrict A.e.target = L'.σ.restrict B.e.target
  rw [A.sigma_restrict,B.sigma_restrict,heq]
  rfl

end Curvature.Bel.Cuts.Level
