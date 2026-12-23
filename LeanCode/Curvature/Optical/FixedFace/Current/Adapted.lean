import Curvature.Optical.FixedFace.Components
import Curvature.Optical.FixedFace.Current.CylinderFrame
import Curvature.Optical.FixedFace.Plane

/-!
# The slice bundle of the face in the adapted frame

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`. The adapted frame restricted to the
face is a frame of the slice bundle, whose connection has the spatial entries of the connection of
the slab. Hence `∇^E_X k` has the entries of the derivative of k in the pushed direction.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Cylinder.Data
open Transported Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    {A : Data I g t u s u₀} {z : Base} (C : Connection.Setting I g t)

set_option backward.isDefEq.respectTransparency false

theorem adapted_spatial (i : Fin 3) : A.IsSpatial (A.restrict (C.e i.succ)) := fun z _ => by
  have h := C.gram (A.Φ z) 0 i.succ
  rw [C.e_zero,if_neg (Fin.succ_ne_zero i).symm] at h
  exact h

/-- The connection of the slice bundle in an adapted frame of the ambient manifold. -/
theorem nabla_adapted (hz : z ∈ domain s) (V : Base) (i : Fin 3) :
    A.nablaE (A.restrict (C.e i.succ)) z V =
      ∑ m : Fin 3, C.Aform (A.Φ z) (A.push z V) m.succ i.succ • C.e m.succ (A.Φ z) := by
  have hT : C.e 0 (A.Φ z) = A.T (A.Φ z) := congrFun C.e_zero _
  rw [A.nablaE_full hz,A.full_restrict (Y := C.e i.succ) (C.smooth _) hz]
  refine (congrArg (A.project _) (C.derivative_frame (A.Φ z) (A.push z V) i.succ)).trans ?_
  rw [Fin.sum_univ_succ,project_add,project_smul,hT,project_T,smul_zero,zero_add,
    ← A.spatialMap_apply,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,A.spatialMap_apply]
  exact congrArg _ (A.project_fix (adapted_spatial C m z hz))

end Curvature.Optical.Cylinder.Data

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ η K : ℝ} (B : Lapse.Data S Λ η)

/-- The entries of the covariant derivative on the slices of a form with entries q, in an arbitrary
direction X of the slab. -/
def slotEntry (q : Fin 3 → Fin 3 → ChartPoint → ℝ) (i j : Fin 3) (p X : ChartPoint) : ℝ :=
  fderivWithin ℝ (q i j) (Lapse.slab S) p X - ∑ m : Fin 3, B.Aform p X m.succ i.succ * q m j p -
    ∑ m : Fin 3, B.Aform p X m.succ j.succ * q i m p

theorem Aform_linear (p X Y : ChartPoint) (c : ℝ) (i j : Fin 4) :
    B.Aform p (c • X + Y) i j = c * B.Aform p X i j + B.Aform p Y i j := by
  change (B.frame p).repr (B.derivative _ p (c • X + Y)) i = _
  rw [map_add,map_smul,map_add,map_smul]
  rfl

/-- The entries as linear functions of the direction. -/
def slotMap (q : Fin 3 → Fin 3 → ChartPoint → ℝ) (i j : Fin 3) (p : ChartPoint) :
    ChartPoint →ₗ[ℝ] ℝ where
  toFun := slotEntry B q i j p
  map_add' X Y := by
    have h (a b : Fin 4) := Aform_linear B p X Y 1 a b
    simp only [one_smul,one_mul] at h
    simp only [slotEntry,map_add,h,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    have h₀ (a b : Fin 4) : B.Aform p 0 a b = 0 := by
      have h := Aform_linear B p 0 0 1 a b
      simp only [smul_zero,add_zero,one_mul] at h
      linarith
    have h (a b : Fin 4) := Aform_linear B p X 0 c a b
    simp only [add_zero,h₀] at h
    simp only [slotEntry,map_smul,h,smul_eq_mul,mul_assoc,← Finset.mul_sum,RingHom.id_apply]
    ring

theorem slotMap_apply (q : Fin 3 → Fin 3 → ChartPoint → ℝ) (i j : Fin 3) (p X : ChartPoint) :
    slotMap B q i j p X = slotEntry B q i j p X := rfl

/-- In a frame direction these are the entries of the leaf derivative. -/
theorem slotEntry_frame {p : ChartPoint} (hp : p ∈ Lapse.slab S) (l i j : Fin 3) :
    slotEntry B B.kk i j p (B.e l.succ p) = B.dkk l i j p := by
  have h := B.ds_kk hp l i j
  rw [Lapse.Framed.ds] at h
  rw [slotEntry,h]
  rfl

namespace Charts

variable {B} (C : Charts B K) (v : ℝ) {s : ℝ} {z : Base} (hs : s ∈ Ioc 0 S)
include hs

local notation "𝓐" => C.cylinder v hs
local notation "𝓢" => setting B
local notation "D" => domain s

omit hs in
/-- The adapted spatial frame along the face. -/
abbrev adapted (_hs : s ∈ Ioc 0 S) (i : Fin 3) : (C.cylinder v _hs).Section :=
  (C.cylinder v _hs).restrict ((setting B).e i.succ)

/-- The derivative of the face map in the coordinates of the slab. -/
theorem push_face (hz : z ∈ D) (V : Base) :
    dι (C.face v z) ((𝓐).push z V) = fderivWithin ℝ (C.faceIn v) D z V :=
  C.face_deriv v hs hz V

theorem face_Aform (hz : z ∈ D) (V : Base) : (𝓢).Aform (C.face v z) ((𝓐).push z V) =
    B.Aform (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z V) := by
  rw [setting_Aform,C.incl_face v (times_mem hs hz)]
  exact congrArg _ (C.push_face v hs hz V)

theorem kForm_adapted (hz : z ∈ D) (i j : Fin 3) :
    (𝓐).kForm z (C.adapted v hs i z) (C.adapted v hs j z) = B.kk i j (C.faceIn v z) :=
  (setting_k B (C.face v z) i j).trans (by rw [C.incl_face v (times_mem hs hz)])

/-- The derivative of a function of the slab along the face. -/
theorem face_chain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) (hz : z ∈ D) (V : Base) :
    fderivWithin ℝ (fun y => f (C.faceIn v y)) D z V =
      fderivWithin ℝ f (Lapse.slab S) (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z V) := by
  have hd := (((C.faceIn_on v hs) z hz).differentiableWithinAt (by simp))
  have hf' := (hf _ (C.faceIn_maps v hs hz)).differentiableWithinAt (by simp)
  exact DFunLike.congr_fun (fderivWithin_comp z hf' hd (C.faceIn_maps v hs)
    (domain_unique hs z hz)) V

/-- The derivative of the second form on the slice bundle in the adapted frame. -/
theorem nablaForm_adapted (hz : z ∈ D) (V : Base) (i j : Fin 3) :
    (𝓐).nablaForm (𝓐).kForm z V (C.adapted v hs i z) (C.adapted v hs j z) =
      slotEntry B B.kk i j (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z V) := by
  have he : fderivWithin ℝ (fun y => (𝓐).kForm y (C.adapted v hs i y) (C.adapted v hs j y)) D z =
      fderivWithin ℝ (fun y => B.kk i j (C.faceIn v y)) D z :=
    fderivWithin_congr (fun y hy => C.kForm_adapted v hs hy i j) (C.kForm_adapted v hs hz i j)
  rw [← (Cylinder.Data.kForm_smooth (𝓢)).slot (F := C.adapted v hs i) (G := C.adapted v hs j)
    ((𝓐).regular_restrict ((𝓢).smooth i.succ)) (Cylinder.Data.adapted_spatial (𝓢) i)
    ((𝓐).regular_restrict ((𝓢).smooth j.succ)) (Cylinder.Data.adapted_spatial (𝓢) j) hz,
    Cylinder.Data.slotDerivative,he,
    C.face_chain v hs (B.kk_smooth i j) hz,slotEntry,
    Cylinder.Data.nabla_adapted (𝓢) hz,Cylinder.Data.nabla_adapted (𝓢) hz]
  have hA := C.face_Aform v hs hz V
  have h₁ : (𝓐).kForm z (∑ m : Fin 3, (𝓢).Aform ((𝓐).Φ z) ((𝓐).push z V) m.succ i.succ •
      (𝓢).e m.succ ((𝓐).Φ z)) (C.adapted v hs j z) =
      ∑ m : Fin 3, B.Aform (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z V) m.succ i.succ *
        B.kk m j (C.faceIn v z) := by
    rw [map_sum,sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,smul_apply,smul_eq_mul]
    exact congrArg₂ (· * ·) (congrFun (congrFun hA _) _) (C.kForm_adapted v hs hz m j)
  have h₂ : (𝓐).kForm z (C.adapted v hs i z) (∑ m : Fin 3,
      (𝓢).Aform ((𝓐).Φ z) ((𝓐).push z V) m.succ j.succ • (𝓢).e m.succ ((𝓐).Φ z)) =
      ∑ m : Fin 3, B.Aform (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z V) m.succ j.succ *
        B.kk i m (C.faceIn v z) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,smul_eq_mul]
    exact congrArg₂ (· * ·) (congrFun (congrFun hA _) _) (C.kForm_adapted v hs hz i m)
  rw [h₁,h₂]

end Charts
end Curvature.Optical.FixedFace
