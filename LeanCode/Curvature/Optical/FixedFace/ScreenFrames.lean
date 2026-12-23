import Curvature.Optical.FixedFace.ProjectedPointwise

/-!
# Independence of the screen frame

For `st:fd109-1:cylinder-energy`. The square sum of `∇_X^E k` over the directions `X = L,e₁,e₂`
and all ordered spatial slots `V,e₁,e₂` has the same value for every orthonormal pair `(e₁,e₂)` of
`V^⊥` in the slice. In every slot and in the screen directions it is the metric square of a linear
form. The energy bound therefore holds for every choice of the screen frames on the face.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one two)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm arrayNorm_sq)
open MeasureTheory
open NormalizedPhase.Interval
open Projection

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The square sum of a linear form over an orthonormal pair of `N^⊥` does not depend on the
pair. -/
theorem pair_square {g : Form ChartSpace} {N : ChartSpace} (hN : g N N = 1)
    (hs : ∀ v w, g v w = g w v) {e f : Fin 2 → ChartSpace} (he : ScreenPair g N e)
    (hf : ScreenPair g N f) (l : ChartSpace →L[ℝ] ℝ) : ∑ i, l (e i) ^ 2 = ∑ i, l (f i) ^ 2 := by
  have h := size_frames (he.triple hN hs) (hf.triple hN hs) (by simp) hs (one l)
  rw [size_single _ (P := fun i => l ((Fin.cons N e : Fin 3 → ChartSpace) i)) fun _ => rfl,
    size_single _ (P := fun i => l ((Fin.cons N f : Fin 3 → ChartSpace) i)) fun _ => rfl] at h
  have h' := congrArg (· ^ 2) h
  simp only [arrayNorm_sq,Fin.sum_univ_succ (n := 2),Fin.cons_zero,Fin.cons_succ] at h'
  exact add_left_cancel h'

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "D" => domain s

/-- The spatial slots `V,e₁,e₂` of a screen frame. -/
def screenSlots (z : Base) (e : Fin 2 → ChartSpace) : Fin 3 → ChartSpace :=
  Fin.cons (V B C.U (C.faceIn v z)) e

/-- The directions `L,e₁,e₂` of a screen frame. -/
def screenDirections (z : Base) (e : Fin 2 → ChartSpace) : Fin 3 → ChartPoint :=
  Fin.cons (L B C.U (C.faceIn v z)) fun i => (0,e i)

/-- The square sum of `∇_X^E k` over `X = L,e₁,e₂` and all ordered slots `V,e₁,e₂`. -/
def screenSq (z : Base) (e : Fin 2 → ChartSpace) : ℝ := ∑ i, ∑ j, ∑ a,
  nablaE B.toFramed (fun y => two (B.product.k y)) (C.faceIn v z) (C.screenDirections v z e i)
    ![C.screenSlots v z e j,C.screenSlots v z e a] ^ 2

/-- The derivative of the face along the generator is L. -/
theorem face_generator (hz : z ∈ D) :
    fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z 0) = L B C.U (C.faceIn v z) := by
  refine (C.push_face v hs hz ((𝓐).frame z 0)).symm.trans ?_
  refine (congrArg (dι (C.face v z)) ((𝓐).push_generator hz)).trans ?_
  exact (C.L_cylinder (C.face v z)).trans (congrArg (L B C.U) (C.incl_face v (times_mem hs hz)))

theorem face_screen (hz : z ∈ D) (j : Fin 2) :
    fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z j.succ) = (0,screenFrame C v hs z j) := by
  have h := C.lift_face v hs hz ((𝓐).axes z j)
  exact (C.push_face v hs hz ((𝓐).frame z j.succ)).symm.trans h

/-- The square sum of the face in the entries of the adapted slice frame. -/
theorem spatialSq_entries (hz : z ∈ D) : C.spatialSq v hs z =
    ∑ i, ∑ j, ∑ a, slotEntry B B.kk j a (C.faceIn v z)
      (fderivWithin ℝ (C.faceIn v) D z ((𝓐).frame z i)) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cylinder.Data.frame_square (setting B) hz]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    congrArg (· ^ 2) (C.nablaForm_adapted v hs hz _ j a)

include hs in
/-- The slots `V,e₁,e₂` may be replaced by the adapted slice frame. -/
theorem slots_entries (hz : z ∈ D) {e : Fin 2 → ChartSpace}
    (he : ScreenPair (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) e) (Y : ChartPoint) :
    ∑ j, ∑ a, nablaE B.toFramed (fun y => two (B.product.k y)) (C.faceIn v z) Y
        ![C.screenSlots v z e j,C.screenSlots v z e a] ^ 2 =
      ∑ j, ∑ a, slotEntry B B.kk j a (C.faceIn v z) Y ^ 2 := by
  have hp := C.face_mem v hs hz
  have hN := face_splitting C v hs hz
  have h := size_frames (he.triple (hN.unit z hz) (hN.symm z hz)) (slotFrame_ortho B hp) (by simp)
    (hN.symm z hz) (nablaE B.toFramed (fun y => two (B.product.k y)) (C.faceIn v z) Y)
  rw [size_pair _ (P := fun q => nablaE B.toFramed (fun y => two (B.product.k y)) (C.faceIn v z) Y
      ![C.screenSlots v z e q.1,C.screenSlots v z e q.2]) fun I => congrArg _
        (funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)),
    size_pair _ (P := fun q => slotEntry B B.kk q.1 q.2 (C.faceIn v z) Y)
      (nablaE_two B hp Y)] at h
  have h' := congrArg (· ^ 2) h
  simpa only [arrayNorm_sq,Fintype.sum_prod_type] using h'

/-- The square sum over the directions `L,e₁,e₂` and all ordered spatial slots is the same for
every orthonormal screen frame. -/
theorem spatialSq_screen (hz : z ∈ D) {e : Fin 2 → ChartSpace}
    (he : ScreenPair (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) e) :
    C.spatialSq v hs z = C.screenSq v z e := by
  have hN := face_splitting C v hs hz
  have hd (j a : Fin 3) := pair_square (hN.unit z hz) (hN.symm z hz) (screenFrame_pair C v hs hz) he
    ((slotMap B B.kk j a (C.faceIn v z)).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ ChartSpace))
  have hd' (j a : Fin 3) : ∑ i, slotEntry B B.kk j a (C.faceIn v z) (0,screenFrame C v hs z i) ^ 2 =
      ∑ i, slotEntry B B.kk j a (C.faceIn v z) (0,e i) ^ 2 := hd j a
  have hc (q : Fin 2 → ChartSpace) :
      ∑ i, ∑ j, ∑ a, slotEntry B B.kk j a (C.faceIn v z) (0,q i) ^ 2 =
        ∑ j, ∑ a, ∑ i, slotEntry B B.kk j a (C.faceIn v z) (0,q i) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  let Q (Y : ChartPoint) : ℝ := ∑ j, ∑ a, slotEntry B B.kk j a (C.faceIn v z) Y ^ 2
  have h₁ : C.spatialSq v hs z =
      Q (L B C.U (C.faceIn v z)) + ∑ i, Q (0,screenFrame C v hs z i) := by
    refine (C.spatialSq_entries v hs hz).trans ((Fin.sum_univ_succ (n := 2) _).trans ?_)
    exact congrArg₂ (· + ·) (congrArg Q (C.face_generator v hs hz))
      (Finset.sum_congr rfl fun i _ => congrArg Q (C.face_screen v hs hz i))
  have h₂ : C.screenSq v z e = Q (L B C.U (C.faceIn v z)) + ∑ i, Q (0,e i) :=
    (Finset.sum_congr rfl fun i _ => C.slots_entries v hs hz he _).trans
      (Fin.sum_univ_succ (n := 2) _)
  rw [h₁,h₂]
  refine congrArg _ ((hc _).trans (Eq.trans ?_ (hc e).symm))
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => hd' j a

end Charts

/-- **Lemma** `st:fd109-1:cylinder-energy` for an arbitrary choice of orthonormal screen frames
`(e₁,e₂)` on the face. The constant depends on K and Λ only. -/
theorem cylinder_energy_screen (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η →
        ∀ e : Base → Fin 2 → ChartSpace, (∀ z ∈ domain s,
          ScreenPair (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) (e z)) →
        eLpNorm (fun z => √(∑ i, F.cylinder.lengthSq z (F.cylinder.K z (F.cylinder.frame z i))))
            2 F.plane.ν +
          eLpNorm (fun z => √(F.cylinder.square (F.cylinder.D F.cylinder.K) z)) 2 F.plane.ν +
            eLpNorm (fun z => √(C.screenSq v z (e z))) 2 F.plane.ν ≤ ENNReal.ofReal (c*η) := by
  obtain ⟨c,hc,H⟩ := cylinder_energy K Λ hK hΛ
  refine ⟨c,hc,fun S η B C v s h F hG e he => (H S η B C v s h F hG).trans' (add_le_add le_rfl ?_)⟩
  refine (eLpNorm_congr_ae ?_).le
  filter_upwards [C.ν_domain v F.time] with z hz
  rw [C.spatialSq_screen v F.time hz (he z hz)]

end Curvature.Optical.FixedFace
