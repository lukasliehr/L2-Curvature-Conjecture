import Curvature.Optical.FixedFace.Combinations
import Curvature.Optical.FixedFace.CylinderEnergy
import Curvature.Optical.FixedFace.Fields
import Curvature.Optical.FixedFace.SliceEntries

/-!
# Pointwise bounds for the optical projections on a fixed face

For `st:fd109-1:energy-projections`. In the orthonormal frame `(V,e₁,e₂)` every projection is a
block of k or of `a^♭`, so its length is at most `|k|+|a|`. The three derivatives along the frame
`(L,e₁,e₂)` are bounded by `∇^E k`, by `∇^E a^♭` and by one product `|w|(|k|+|a|)` per slot, where
`|w| ≤ |χ|+|k|+|a|` since w is dual to `κ̄` or to `θ(e_i,·)`.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Cylinder.Data

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t u : M → ℝ}
  {s u₀ : ℝ} {A : Data I g t u s u₀} {z : Base}

set_option backward.isDefEq.respectTransparency false

/-- The square sum of a bilinear form over the slice does not depend on the frame. -/
theorem frame_square (C : Connection.Setting I g t) (hz : z ∈ domain s)
    (P : TangentSpace I (A.Φ z) →L[ℝ] TangentSpace I (A.Φ z) →L[ℝ] ℝ) :
    ∑ i, ∑ a, P (A.spatialFrame i z) (A.spatialFrame a z) ^ 2 =
      ∑ i : Fin 3, ∑ a : Fin 3, P (C.e i.succ (A.Φ z)) (C.e a.succ (A.Φ z)) ^ 2 := by
  let L (F G : TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ) :
      TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ := F.smulRight G
  have h₁ (i : Fin 3) := frame_trace C hz (L (P (A.spatialFrame i z)).toLinearMap
    (P (A.spatialFrame i z)).toLinearMap)
  let F (j : Fin 3) : TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ :=
    { toFun := fun Y => P Y (C.e j.succ (A.Φ z))
      map_add' := fun Y Y' => by rw [map_add,add_apply]
      map_smul' := fun c Y => by rw [map_smul,smul_apply]; rfl }
  have h₂ (j : Fin 3) := frame_trace C hz (L (F j) (F j))
  have e₁ (i : Fin 3) : ∑ a, P (A.spatialFrame i z) (A.spatialFrame a z) ^ 2 =
      ∑ j : Fin 3, P (A.spatialFrame i z) (C.e j.succ (A.Φ z)) ^ 2 :=
    (Finset.sum_congr rfl fun j _ => sq _).trans ((h₁ i).trans
      (Finset.sum_congr rfl fun j _ => (sq _).symm))
  have e₂ (j : Fin 3) : ∑ i, P (A.spatialFrame i z) (C.e j.succ (A.Φ z)) ^ 2 =
      ∑ i : Fin 3, P (C.e i.succ (A.Φ z)) (C.e j.succ (A.Φ z)) ^ 2 :=
    (Finset.sum_congr rfl fun i _ => sq _).trans ((h₂ j).trans
      (Finset.sum_congr rfl fun i _ => (sq _).symm))
  simp only [e₁]
  rw [Finset.sum_comm]
  simp only [e₂]
  exact Finset.sum_comm

end Curvature.Optical.Cylinder.Data

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex arrayNorm_sq)
open Heat.Plane (X)
open Lapse (arrayNorm_injective arrayNorm_sum arrayNorm_two)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)
open Tensor (metricNorm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Sizes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : Fin 3 → F)

theorem size_single {T : F [×1]→L[ℝ] ℝ} {P : Fin 3 → ℝ}
    (h : ∀ I : Fin 1 → Fin 3, T (e ∘ I) = P (I 0)) : size e T = arrayNorm P := by
  rw [← arrayNorm_reindex (Equiv.funUnique (Fin 1) (Fin 3)) P,size,funext h]
  rfl

theorem size_pair {T : F [×2]→L[ℝ] ℝ} {P : Fin 3 × Fin 3 → ℝ}
    (h : ∀ I : Fin 2 → Fin 3, T (e ∘ I) = P (I 0,I 1)) : size e T = arrayNorm P := by
  rw [← arrayNorm_reindex (finTwoArrowEquiv (Fin 3)) P,size,funext h]
  rfl

end Sizes

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "𝓢" => setting B
local notation "D" => domain s

/-! ## The undifferentiated blocks -/

theorem second_size (p : ChartPoint) :
    size (slotFrame B p) (two (B.product.k p)) = len (secondEntries B) p :=
  size_pair _ fun I => second_entry B p (I 0) (I 1)

theorem log_entries {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    size (slotFrame B p) (one (acceleration B p)) = len B.aa p :=
  size_single _ fun I => acceleration_entry B hp (I 0)

/-- The size `|k|+|a|` on the face. -/
def fieldSize (z : Base) : ℝ := len (secondEntries B) (C.faceIn v z) + len B.aa (C.faceIn v z)

theorem fieldSize_nonneg (z : Base) : 0 ≤ C.fieldSize v z :=
  add_nonneg (len_nonneg _ _) (len_nonneg _ _)

include hs in
theorem face_mem (hz : z ∈ D) : C.faceIn v z ∈ Lapse.slab S := C.faceIn_maps v hs hz

/-- The orthonormal frame `(V,e₁,e₂)` of the slice. -/
def screenTriple (z : Base) : Fin 3 → ChartSpace :=
  Fin.cons (V B C.U (C.faceIn v z)) (screenFrame C v hs z)

theorem screenTriple_ortho (hz : z ∈ D) :
    Ortho (B.g (C.faceIn v z)) (C.screenTriple v hs z) := by
  have hN := face_splitting C v hs hz
  exact (screenFrame_pair C v hs hz).triple (hN.unit z hz) (hN.symm z hz)

theorem triple_size {r : ℕ} (hz : z ∈ D) (T : ChartSpace [×r]→L[ℝ] ℝ) :
    size (C.screenTriple v hs z) T = size (slotFrame B (C.faceIn v z)) T :=
  size_frames (C.screenTriple_ortho v hs hz) (slotFrame_ortho B (C.face_mem v hs hz)) (by simp)
    ((face_splitting C v hs hz).symm z hz) T

theorem second_triple (hz : z ∈ D) : arrayNorm (fun p : Fin 3 × Fin 3 => B.product.k (C.faceIn v z)
    (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2)) =
      len (secondEntries B) (C.faceIn v z) := by
  rw [← second_size,← C.triple_size v hs hz]
  exact (size_pair _ fun I => rfl).symm

theorem log_triple (hz : z ∈ D) : arrayNorm (fun i : Fin 3 => acceleration B (C.faceIn v z)
    (C.screenTriple v hs z i)) = len B.aa (C.faceIn v z) := by
  rw [← log_entries (C.face_mem v hs hz),← C.triple_size v hs hz]
  exact (size_single _ fun I => rfl).symm

/-- The blocks of `a^♭` are not longer than `a^♭`. -/
theorem one_values (hz : z ∈ D) :
    (𝓗).length (normalOne C v (acceleration B)) z ≤ len B.aa (C.faceIn v z) ∧
      (𝓗).length (screenOne C v (acceleration B)) z ≤ len B.aa (C.faceIn v z) := by
  have h := (size_insertion C v hs hz (slotFrame_ortho B (C.face_mem v hs hz))
    (one (acceleration B (C.faceIn v z)))).trans (log_entries (C.face_mem v hs hz))
  constructor
  · refine le_trans ?_ h.le
    rw [normalOne_eq]
    exact (norm_le_size C v hs hz (form_planeField C v _ z)).trans (size_row _ _)
  · refine le_trans ?_ h.le
    rw [screenOne_eq]
    exact norm_le_size C v hs hz (form_planeField C v _ z)

/-- The blocks of k are not longer than k. -/
theorem two_values (hz : z ∈ D) :
    (𝓗).length (normalTwo C v B.product.k) z ≤ len (secondEntries B) (C.faceIn v z) ∧
      (𝓗).length (mixedTwo C v B.product.k) z ≤ len (secondEntries B) (C.faceIn v z) ∧
        (𝓗).length (screenTwo C v B.product.k) z ≤ len (secondEntries B) (C.faceIn v z) := by
  have h := (size_insertion C v hs hz (slotFrame_ortho B (C.face_mem v hs hz))
    (two (B.product.k (C.faceIn v z)))).trans (second_size (C.faceIn v z))
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ h.le
    rw [normalTwo_eq]
    exact (norm_le_size C v hs hz (form_planeField C v _ z)).trans
      ((size_row _ _).trans (size_row _ _))
  · refine le_trans ?_ h.le
    rw [mixedTwo_eq]
    exact (norm_le_size C v hs hz (form_planeField C v _ z)).trans (size_row _ _)
  · refine le_trans ?_ h.le
    rw [screenTwo_eq]
    exact norm_le_size C v hs hz (form_planeField C v _ z)

/-! ## The rotation of V -/

/-- The size `|χ|+|k|+|a|` of the rotation of V along the face. -/
def turnSize (z : Base) : ℝ := (𝓗).length (C.shear v) z + C.fieldSize v z

theorem fieldSize_turn (z : Base) : C.fieldSize v z ≤ C.turnSize v hs z :=
  le_add_of_nonneg_left (Real.sqrt_nonneg _)

theorem turnSize_nonneg (z : Base) : 0 ≤ C.turnSize v hs z :=
  (C.fieldSize_nonneg v z).trans (C.fieldSize_turn v hs z)

/-- A row of χ is not longer than χ. -/
theorem shear_row (hz : z ∈ D) (j : Fin 2) : (arrayNorm fun i : Fin 2 =>
    C.chi v z ((𝓐).axes z j) ((𝓐).axes z i)) ≤ (𝓗).length (C.shear v) z := by
  let P : (Fin 2 → Fin 2) → ℝ := fun w => form (C.shear v z) ((𝓐).axes z ∘ w)
  have h₁ : (𝓗).length (C.shear v) z = arrayNorm P :=
    norm_array (H := 𝓗) (C.plane_axes v hs hz) (C.shear v z)
  have h₂ : (fun i : Fin 2 => C.chi v z ((𝓐).axes z j) ((𝓐).axes z i)) =
      P ∘ fun i : Fin 2 => ![j,i] :=
    funext fun i => (form_bilinear (z := z) (C.chi v) ((𝓐).axes z ∘ ![j,i])).symm
  rw [h₁,h₂]
  exact arrayNorm_injective (fun a b h => congrFun h 1) P

theorem turn_le (hz : z ∈ D) (i : Fin 3) :
    turnLength (s := s) C v z ((𝓐).frame z i) ≤ C.turnSize v hs z := by
  have hk := C.second_triple v hs hz
  have ha := C.log_triple v hs hz
  have hn (W : Base) : 0 ≤ turnLength (s := s) C v z W := Real.sqrt_nonneg _
  have hχ : 0 ≤ (𝓗).length (C.shear v) z := Real.sqrt_nonneg _
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : turnLength (s := s) C v z ((𝓐).frame z 0) = arrayNorm fun i : Fin 2 =>
        B.product.k (C.faceIn v z) (C.screenTriple v hs z 0) (C.screenTriple v hs z i.succ) -
          acceleration B (C.faceIn v z) (C.screenTriple v hs z i.succ) := by
      rw [← Real.sqrt_sq (hn ((𝓐).frame z 0))]
      refine congrArg Real.sqrt ((turnLength_generator C v hs hz).trans
        (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (C.cylinder_κBar v hs hz _)))
    rw [h,turnSize,fieldSize,← hk,← ha]
    refine (arrayNorm_two _ _).trans (le_add_of_nonneg_of_le hχ (add_le_add ?_ ?_))
    · exact arrayNorm_injective (φ := fun i : Fin 2 => ((0 : Fin 3),i.succ))
        (fun a b h => Fin.succ_injective _ (Prod.mk.inj h).2) fun p : Fin 3 × Fin 3 =>
          B.product.k (C.faceIn v z) (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2)
    · exact arrayNorm_injective (Fin.succ_injective 2) fun i =>
        acceleration B (C.faceIn v z) (C.screenTriple v hs z i)
  · have h : turnLength (s := s) C v z ((𝓐).frame z j.succ) = arrayNorm fun i : Fin 2 =>
        C.chi v z ((𝓐).axes z j) ((𝓐).axes z i) + B.product.k (C.faceIn v z)
          (C.screenTriple v hs z j.succ) (C.screenTriple v hs z i.succ) := by
      rw [← Real.sqrt_sq (hn ((𝓐).frame z j.succ))]
      refine congrArg Real.sqrt ((turnLength_screen C v hs hz ((𝓐).axes z j)).trans
        (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_))
      exact congrArg₂ (· + ·) (C.cylinder_χ v hs hz _ _) (C.cylinder_kP v hs hz _ _)
    rw [h,turnSize,fieldSize,← hk]
    refine (arrayNorm_sum _ _).trans (add_le_add (C.shear_row v hs hz j)
      (le_add_of_le_of_nonneg ?_ (len_nonneg _ _)))
    exact arrayNorm_injective (φ := fun i : Fin 2 => (j.succ,i.succ))
      (fun a b h => Fin.succ_injective _ (Prod.mk.inj h).2) fun p : Fin 3 × Fin 3 =>
        B.product.k (C.faceIn v z) (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2)

/-! ## The derivatives of k and of the acceleration -/

/-- The derivatives of k along the frame of the face. -/
theorem second_derivative (hz : z ∈ D) (i : Fin 3) :
    size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed (fun y => two (B.product.k y))
      (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i))) ≤
        √(C.spatialSq v hs z) := by
  rw [size_pair _ (P := fun p => slotEntry B B.kk p.1 p.2 (C.faceIn v z)
    (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i))) (nablaE_two B (C.face_mem v hs hz) _)]
  refine Real.sqrt_le_sqrt ?_
  have h : ∑ p : Fin 3 × Fin 3, slotEntry B B.kk p.1 p.2 (C.faceIn v z)
      (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i)) ^ 2 =
        ∑ j, ∑ a, (𝓐).nablaForm (𝓐).kForm z ((𝓐).frame z i)
          ((𝓐).spatialFrame j z) ((𝓐).spatialFrame a z) ^ 2 := by
    rw [Cylinder.Data.frame_square (𝓢) hz,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      congrArg (· ^ 2) (C.nablaForm_adapted v hs hz _ j a).symm
  rw [h]
  exact Finset.single_le_sum (f := fun i => ∑ j, ∑ a, (𝓐).nablaForm (𝓐).kForm z ((𝓐).frame z i)
    ((𝓐).spatialFrame j z) ((𝓐).spatialFrame a z) ^ 2) (fun i _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- A unit slice vector in the adapted frame. -/
theorem unit_coordinates {p : ChartPoint} (hp : p ∈ Lapse.slab S) {Y : ChartSpace}
    (hY : B.g p Y Y = 1) (hsym : ∀ v w, B.g p v w = B.g p w v) :
    ∃ x : Fin 3 → ℝ, arrayNorm x ≤ 1 ∧ ((0:ℝ),Y) = ∑ l, x l • B.e l.succ p := by
  have he := slotFrame_ortho B hp
  refine ⟨fun l => B.g p (slotFrame B p l) Y,?_,?_⟩
  · rw [arrayNorm,← he.square (by simp) hsym Y,hY,Real.sqrt_one]
  · have h (l : Fin 3) : B.e l.succ p = ((0:ℝ),slotFrame B p l) := B.e_succ hp l
    conv_lhs => rw [he.expand (by simp) Y]
    simp only [h,Prod.smul_mk,smul_zero,Fin.sum_univ_three,Prod.mk_add_mk,add_zero]

/-- The frame `(L,e₁,e₂)` consists of unit slice vectors, up to a multiple of T. -/
theorem face_direction (hz : z ∈ D) (i : Fin 3) : ∃ (c : ℝ) (x : Fin 3 → ℝ), |c| ≤ 1 ∧
    arrayNorm x ≤ 1 ∧ fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i) =
      c • B.e 0 (C.faceIn v z) + ∑ l, x l • B.e l.succ (C.faceIn v z) := by
  have hp := C.face_mem v hs hz
  have hN := face_splitting C v hs hz
  refine Fin.cases ?_ (fun j => ?_) i
  · obtain ⟨x,hx,h⟩ := unit_coordinates hp (hN.unit z hz) (hN.symm z hz)
    refine ⟨1,x,by norm_num,hx,?_⟩
    rw [← h,one_smul,B.e_zero hp]
    refine (C.push_face v hs hz ((𝓐).frame z 0)).symm.trans ?_
    refine (congrArg (dι (C.face v z)) ((𝓐).push_generator hz)).trans ?_
    exact (C.L_cylinder (C.face v z)).trans (congrArg (L B C.U) (C.incl_face v (times_mem hs hz)))
  · have hu : B.g (C.faceIn v z) (slope C v z ((𝓐).axes z j)) (slope C v z ((𝓐).axes z j)) = 1 :=
      ((screenFrame_pair C v hs hz).ortho j j).trans (if_pos rfl)
    obtain ⟨x,hx,h⟩ := unit_coordinates hp hu (hN.symm z hz)
    refine ⟨0,x,by norm_num,hx,?_⟩
    rw [← h,zero_smul,zero_add]
    exact (C.push_face v hs hz ((𝓐).frame z j.succ)).symm.trans (C.lift_face v hs hz _)

/-- The derivatives of `a^♭` along the frame of the face. -/
theorem log_derivative (hz : z ∈ D) (i : Fin 3) :
    size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed (fun y => one (acceleration B y))
      (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i))) ≤
        2 * B.gradientLength (B.dT B.n) (C.faceIn v z) + 2 * B.hessianLength B.n (C.faceIn v z) +
          (len (secondEntries B) (C.faceIn v z) * len B.aa (C.faceIn v z) +
            len B.aa (C.faceIn v z) ^ 2) := by
  have hp := C.face_mem v hs hz
  obtain ⟨c,x,hc,hx,h⟩ := C.face_direction v hs hz i
  rw [size_single _ (P := fun a => logEntry B a (C.faceIn v z)
    (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i))) (nablaE_one B hp _),h]
  exact log_size B hp hc hx

/-! ## The five fields -/

/-- The common bound for the derivatives of the five fields. -/
def derivativeSize (z : Base) : ℝ := √(C.spatialSq v hs z) +
  2 * B.gradientLength (B.dT B.n) (C.faceIn v z) + 2 * B.hessianLength B.n (C.faceIn v z) +
    2 * (C.turnSize v hs z * C.fieldSize v z)

theorem second_blocks_cov (hz : z ∈ D) (j : Fin 3) :
    let M := √(C.spatialSq v hs z) + 2 * (C.turnSize v hs z *
      len (secondEntries B) (C.faceIn v z))
    metricNorm ((𝓗).flat z) ((𝓗).cov (normalTwo C v B.product.k) ((𝓐).frame z j) z) ≤ M ∧
      metricNorm ((𝓗).flat z) ((𝓗).cov (mixedTwo C v B.product.k) ((𝓐).frame z j) z) ≤ M ∧
        metricNorm ((𝓗).flat z) ((𝓗).cov (screenTwo C v B.product.k) ((𝓐).frame z j) z) ≤ M := by
  have h := two_blocks C v hs (Q := B.product.k) B.second_smooth hz
    (slotFrame_ortho B (C.face_mem v hs hz)) ((𝓐).frame z j)
  have hM : size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed (fun y => two (B.product.k y))
      (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z j))) +
        2 * (turnLength (s := s) C v z ((𝓐).frame z j) *
          size (slotFrame B (C.faceIn v z)) (two (B.product.k (C.faceIn v z)))) ≤
      √(C.spatialSq v hs z) + 2 * (C.turnSize v hs z * len (secondEntries B) (C.faceIn v z)) := by
    rw [second_size]
    exact add_le_add (C.second_derivative v hs hz j) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (C.turn_le v hs hz j) (len_nonneg _ _)) zero_le_two)
  exact ⟨h.1.trans hM,h.2.1.trans hM,h.2.2.trans hM⟩

theorem log_blocks_cov (hz : z ∈ D) (j : Fin 3) :
    let M := 2 * B.gradientLength (B.dT B.n) (C.faceIn v z) +
      2 * B.hessianLength B.n (C.faceIn v z) + 2 * (C.turnSize v hs z * len B.aa (C.faceIn v z))
    metricNorm ((𝓗).flat z) ((𝓗).cov (normalOne C v (acceleration B)) ((𝓐).frame z j) z) ≤ M ∧
      metricNorm ((𝓗).flat z)
        ((𝓗).cov (screenOne C v (acceleration B)) ((𝓐).frame z j) z) ≤ M := by
  have h := one_blocks C v hs (a := acceleration B) (acceleration_smooth B) hz
    (slotFrame_ortho B (C.face_mem v hs hz)) ((𝓐).frame z j)
  have hM : size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed (fun y => one (acceleration B y))
      (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z j))) +
        turnLength (s := s) C v z ((𝓐).frame z j) *
          size (slotFrame B (C.faceIn v z)) (one (acceleration B (C.faceIn v z))) ≤
      2 * B.gradientLength (B.dT B.n) (C.faceIn v z) + 2 * B.hessianLength B.n (C.faceIn v z) +
        2 * (C.turnSize v hs z * len B.aa (C.faceIn v z)) := by
    rw [log_entries (C.face_mem v hs hz)]
    have h₁ := C.log_derivative v hs hz j
    have h₂ := mul_le_mul_of_nonneg_right (C.turn_le v hs hz j) (len_nonneg B.aa (C.faceIn v z))
    have h₃ := mul_le_mul_of_nonneg_right (C.fieldSize_turn v hs z)
      (len_nonneg B.aa (C.faceIn v z))
    rw [fieldSize,add_mul,← sq] at h₃
    linarith only [h₁,h₂,h₃]
  exact ⟨h.1.trans hM,h.2.trans hM⟩

/-- The fields are smooth up to both caps. -/
theorem slabField_smooth (i : Fin 5) : ContDiffOn ℝ ∞ (C.slabField i) (Lapse.slab S) := by
  have hk : ContDiffOn ℝ ∞ B.product.k (Lapse.slab S) := B.second_smooth
  have hV := C.V_smooth.smooth
  have ha := acceleration_smooth B
  have hκ : ContDiffOn ℝ ∞ C.kappa (Lapse.slab S) := hk.clm_apply hV
  have hδ : ContDiffOn ℝ ∞ C.delta (Lapse.slab S) := hκ.clm_apply hV
  have hν : ContDiffOn ℝ ∞ C.accNormal (Lapse.slab S) := ha.clm_apply hV
  have hc {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) : ContDiffOn ℝ ∞
      (fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ChartSpace) (f p))
        (Lapse.slab S) :=
    (hf.smul (contDiffOn_const (c := ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => ChartSpace) (1:ℝ)))).congr fun p _ =>
        ContinuousMultilinearMap.ext fun _ => (mul_one (f p)).symm
  fin_cases i
  · exact one_smooth hκ
  · exact one_smooth (hκ.sub ha)
  · exact hc (hδ.sub hν)
  · exact hc (hδ.add hν)
  · exact two_smooth hk

include hs in
theorem energyField_smooth (i : Fin 5) : Smooth s (C.energyField v i) :=
  C.faceField_smooth v hs (C.slabField_smooth i)

end Charts
end Curvature.Optical.FixedFace
