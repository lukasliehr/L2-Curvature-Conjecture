import Curvature.Geometry.ChartInverse
import Curvature.Optical.MassiveShear.Coefficients.Statement
import Curvature.Optical.MassiveShear.Differentiation.Passage
import Curvature.Optical.MassiveShear.Differentiation.Sheet
import Curvature.Optical.MassiveShear.Split

/-!
# The parallel and the optical chart of a cut

For `st:a19-massive-shear:differentiation`. A cut has the transported chart with the parallel frame
of its face and, over a patch of angles, the optical chart with the frame `E`. Both are charts in
the sense of `Sheet`, and the change of coordinates between them is an isometry of the two plane
metrics.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (Plane)
open Sharp (X)

/-- The slice differential of the phase in the coordinates of `ℝ³`. -/
theorem Geometry.dslice_eq {S : ℝ} (G : Geometry S) (t : ℝ) (x : Space) (θ : Sphere) :
    G.phase.dslice (t,x) θ = fderiv ℝ (fun x => G.phase.u (t,x,θ)) x := by
  rw [PositivePhase.dslice,mvfderiv,mfderiv_eq_fderiv]
  rfl

/-- The columns of a face chart are the derivatives in the plane variable. -/
theorem Face.Z_eq {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) (t : ℝ) (y : X) :
    F.setting.Z (t,y) = fderiv ℝ (fun y => F.x (t,y)) y :=
  mfderiv_eq_fderiv

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} {C₁ C₂ : Sheet G t θ}

/-- The differential of a chart of a cut is injective. -/
theorem immersion (C : Sheet G t θ) (y : X) : Function.Injective (fderiv ℝ C.κ y) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  by_contra hne
  have h₁ := C.metric y w w
  have h₂ : (0:ℝ) < C.L.g y w w := C.L.metric.positive y w hne
  rw [h₁,hw] at h₂
  have h₃ : ((0,0) : ℝ × Space) = 0 := rfl
  rw [h₃,map_zero] at h₂
  exact lt_irrefl _ h₂

/-- Two charts of a cut with the same image are related by an isometry of the planes. -/
def passage (φ : X → X) (hφ : ContDiff ℝ ∞ φ) (hb : Function.Bijective φ)
    (hp : ∀ z, C₂.κ (φ z) = C₁.κ z) : Passage C₁.L C₂.L :=
  have hd (z w : X) : fderiv ℝ C₁.κ z w = fderiv ℝ C₂.κ (φ z) (fderiv ℝ φ z w) := by
    have h₁ : C₁.κ = C₂.κ ∘ φ := funext fun z => (hp z).symm
    rw [h₁]
    exact DFunLike.congr_fun (fderiv_comp z (C₂.smooth.differentiable (by simp) (φ z))
      (hφ.differentiable (by simp) z)) w
  have hi (z : X) : Function.Injective (fderiv ℝ φ z) := fun u w he =>
    C₁.immersion z (by rw [hd,hd,he])
  have hl : IsLocalDiffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ φ := fun z =>
    chart_inverse (by simp) hφ.contMDiff (by
      rw [mfderiv_eq_fderiv]
      exact ⟨hi z,(LinearMap.injective_iff_surjective (f := (fderiv ℝ φ z).toLinearMap)).mp
        (hi z)⟩)
  { map := hl.diffeomorphOfBijective hb
    isometry := fun z u w => by
      change C₁.L.g z u w = C₂.L.g (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z w)
      rw [C₁.metric,C₂.metric,← hd,← hd,Φ_eq (hp z)] }
where
  Φ_eq {z : X} (h : C₂.κ (φ z) = C₁.κ z) : ((t,C₂.κ (φ z)) : ℝ × Space) = (t,C₁.κ z) := by rw [h]

theorem passage_apply (φ : X → X) (hφ : ContDiff ℝ ∞ φ) (hb : Function.Bijective φ)
    (hp : ∀ z, C₂.κ (φ z) = C₁.κ z) (z : X) : (passage φ hφ hb hp).map z = φ z := rfl

end Sheet

namespace Geometry

variable {S : ℝ} {G : Geometry S} (P : Patch) (h : G.Exterior) (hc : G.Coordinates) {t : ℝ}
    (ht : t ∈ Icc 0 S) (v : ℝ) {ϑ : X} (hϑ : ϑ ∈ P.W)

/-- The optical chart of a cut with the frame `E`. -/
def Exterior.sheet : Sheet G t (P.ang ϑ) where
  time := ht
  κ y := G.invA P (t,(v,y),ϑ)
  L := h.plane P hc ht v hϑ
  smooth := contDiff_iff_contDiffAt.mpr fun y => (hc.inv_at P h ht (v,y) hϑ).comp y
    (((contDiff_const (c := v)).prodMk contDiff_id).prodMk contDiff_const).contDiffAt
  level y w := by
    have h₁ : (fun x => G.phase.u (t,x,P.ang ϑ)) ∘ (fun y => G.invA P (t,(v,y),ϑ)) =
        fun _ => v := funext fun y => by
      have h₂ := congrArg Prod.fst (hc.map_inv P ht (v,y) ϑ)
      rw [G.mapA_fst] at h₂
      exact h₂
    have h₃ : DifferentiableAt ℝ (fun y => G.invA P (t,(v,y),ϑ)) y :=
      ((hc.inv_at P h ht (v,y) hϑ).comp y (((contDiff_const (c := v)).prodMk
        contDiff_id).prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    have h₄ : DifferentiableAt ℝ (fun x => G.phase.u (t,x,P.ang ϑ)) (G.invA P (t,(v,y),ϑ)) := by
      by_contra hn
      refine G.phase.dslice_ne (p := (t,G.invA P (t,(v,y),ϑ))) ht (mem_univ (P.ang ϑ)) ?_
      rw [G.dslice_eq,fderiv_zero_of_not_differentiableAt hn]
    have h₅ := fderiv_comp y h₄ h₃
    rw [h₁,fderiv_fun_const] at h₅
    rw [G.dslice_eq]
    exact (DFunLike.congr_fun h₅ w).symm
  metric y u w := by
    have h₁ := ((G.optical_coefficients P h hc (D := Massive.block₂)).columns t ht v ϑ hϑ y).fderiv
    rw [h₁,PhaseSlab.metric_slice]
    simp only [mul_zero,zero_add]
    rfl

end Geometry

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The transported chart of a cut with the parallel frame. -/
def sheet : Sheet D.toGeometry t.val θ where
  time := t.property
  κ y := (D.face v θ).x (t.val,y)
  L := D.cut v θ t
  smooth := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    have h₁ := ((D.face v θ).along (z := (t.val,y))
      (ClosedData.mem (p := (t.val,y)) t.property)).chart
    have h₂ : ContDiffWithinAt ℝ ∞ (fun y : X => (t.val,y)) univ y :=
      (contDiff_const.prodMk contDiff_id).contDiffWithinAt
    have h₃ := h₁.comp y h₂ fun y _ => ClosedData.mem (p := (t.val,y)) t.property
    exact contDiffWithinAt_univ.mp (contDiff_snd.contDiffAt.comp_contDiffWithinAt y h₃)
  level y w := by
    have h₁ := (D.face v θ).level_zero (z := (t.val,y))
      (ClosedData.mem (p := (t.val,y)) t.property) w
    rwa [(D.face v θ).Z_eq] at h₁
  metric y u w := by
    have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
    have h₁ := (D.face v θ).metric_lift hz u w
    rw [(D.face v θ).lift_apply hz,(D.face v θ).lift_apply hz,(D.face v θ).Z_eq] at h₁
    exact h₁.symm

theorem sheet_Φ (y : X) : (D.sheet v θ t).Φ y = (D.face v θ).Φ (t.val,y) := rfl

theorem sheet_E (y : X) (i : Fin 2) : (D.sheet v θ t).E y i = (D.face v θ).E (t.val,y) i := by
  change ((0,fderiv ℝ (fun y => (D.face v θ).x (t.val,y)) y ((D.face v θ).e t.val y i)) :
    ℝ × Space) = (0,(D.face v θ).setting.Z (t.val,y) ((D.face v θ).e t.val y i))
  rw [(D.face v θ).Z_eq]
  rfl

variable (P : Patch) {ϑ : X}

/-- The change from the transported to the optical coordinates of a cut. -/
def change : X → X := fun z => (D.mapA P (t.val,(D.face v (P.ang ϑ)).x (t.val,z),ϑ)).2

theorem change_point (z : X) : D.invA P (t.val,(v,D.change v t P (ϑ := ϑ) z),ϑ) =
    (D.face v (P.ang ϑ)).x (t.val,z) := by
  have hz : (t.val,z) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,z)) t.property
  have h₁ : D.mapA P (t.val,(D.face v (P.ang ϑ)).x (t.val,z),ϑ) =
      (v,D.change v t P (ϑ := ϑ) z) := by
    refine Prod.ext ?_ rfl
    rw [D.mapA_fst]
    exact (D.face v (P.ang ϑ)).level hz
  rw [← h₁,D.coordinates.inv_map P t.property]

theorem change_smooth : ContDiff ℝ ∞ (D.change v t P (ϑ := ϑ)) := by
  obtain ⟨e,he⟩ := D.coordinates.chart P t.property ϑ
  have h₁ : ContDiff ℝ ∞ e := e.contMDiff.contDiff
  have h₂ : D.change v t P (ϑ := ϑ) = fun z => (e ((D.sheet v (P.ang ϑ) t).κ z)).2 :=
    funext fun z => (congrArg Prod.snd (he _)).symm
  rw [h₂]
  exact contDiff_snd.comp (h₁.comp (D.sheet v (P.ang ϑ) t).smooth)

theorem change_bijective : Function.Bijective (D.change v t P (ϑ := ϑ)) := by
  have hb := (D.face v (P.ang ϑ)).bijective
  refine ⟨fun a b he => ?_,fun y => ?_⟩
  · have h₁ : (D.face v (P.ang ϑ)).x (t.val,a) = (D.face v (P.ang ϑ)).x (t.val,b) := by
      rw [← D.change_point v t P a,← D.change_point v t P b,he]
    have h₂ := hb.injOn (ClosedData.mem (p := (t.val,a)) t.property)
      (ClosedData.mem (p := (t.val,b)) t.property) (Prod.ext rfl h₁)
    exact congrArg Prod.snd h₂
  · have h₁ : D.phase.u (t.val,D.invA P (t.val,(v,y),ϑ),P.ang ϑ) = v := by
      have h₂ := congrArg Prod.fst (D.coordinates.map_inv P t.property (v,y) ϑ)
      rwa [D.mapA_fst] at h₂
    obtain ⟨⟨s,z⟩,_,hz⟩ := hb.surjOn (a := (t.val,D.invA P (t.val,(v,y),ϑ))) ⟨t.property,h₁⟩
    have h₃ : s = t.val := congrArg Prod.fst hz
    subst h₃
    refine ⟨z,?_⟩
    have h₄ : (D.face v (P.ang ϑ)).x (t.val,z) = D.invA P (t.val,(v,y),ϑ) := congrArg Prod.snd hz
    rw [change,h₄,D.coordinates.map_inv P t.property]

/-- The isometry from the parallel to the optical chart of a cut. -/
def passage (hϑ : ϑ ∈ P.W) : Passage (D.cut v (P.ang ϑ) t)
    (D.exterior.plane P D.coordinates t.property v hϑ) :=
  Sheet.passage (C₁ := D.sheet v (P.ang ϑ) t)
    (C₂ := D.exterior.sheet P D.coordinates t.property v hϑ) (D.change v t P)
    (D.change_smooth v t P) (D.change_bijective v t P) (D.change_point v t P)

theorem passage_map (hϑ : ϑ ∈ P.W) (z : X) :
    (D.passage v t P hϑ).map z = D.change v t P (ϑ := ϑ) z := rfl

end Prepared

end Curvature.Optical.MassiveShear
