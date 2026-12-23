import Curvature.Optical.FixedFace.Ordinary.Data
import Curvature.Optical.FixedFace.ScreenFrames

/-!
# Oriented screen frames on the ordinary face

For `st:fd109-2:ordinary-data`. At every point of the face, the caps included, there is an
orthonormal screen pair with `(T,V,e₁,e₂)` positive for the adapted frame, and the five curvature
sizes are the square sums of the null components in this frame.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Bel.Null (axis Index)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval
open Projection

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓒" => C.cylinder v hs

/-- The curvature sizes in the screen frame of the section. -/
theorem curvatureSizes_frame (hz : z ∈ domain s) :
    C.curvatureSizes v hs z = slabSizes B (C.faceIn v z) (0,V B C.U (C.faceIn v z))
      fun j => (0,screenFrame C v hs z j) := by
  refine (C.curvatureSizes_slab v hs hz ((𝓒).nullBasis_frame hz) (C.null_zero v hs hz)
    (C.null_three v hs hz)).trans (congrArg (slabSizes B _ _) (funext fun j => ?_))
  have hj : axis ((𝓒).nullBasis hz) j = (𝓒).push z ((𝓒).frame z j.succ) := by
    rw [(𝓒).push_frame_succ,axis,(𝓒).nullBasis_apply hz]
    fin_cases j <;> rfl
  exact (congrArg (dι (C.face v z)) hj).trans
    ((C.face_deriv v hs hz _).trans (C.face_screen v hs hz j))

/-- **Oriented screens.** There is an orthonormal screen pair for which `(T,V,e₁,e₂)` is positive
in the orientation of the adapted frame, and the sizes are those of its null components. -/
theorem exists_screen (hz : z ∈ domain s) : ∃ e : Fin 2 → ChartSpace,
    ScreenPair (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) e ∧
    0 < (B.frame (C.faceIn v z)).det
      ![B.T (C.faceIn v z),(0,V B C.U (C.faceIn v z)),(0,e 0),(0,e 1)] ∧
    C.curvatureSizes v hs z = slabSizes B (C.faceIn v z) (0,V B C.U (C.faceIn v z))
      fun j => (0,e j) := by
  obtain ⟨b,hb,h₀,h₃,ho⟩ := C.exists_frame v hs hz
  have hp := C.faceIn_maps v hs hz
  have hi := C.incl_face v (times_mem hs hz)
  let x (i : Fin 4) : ChartPoint := dι (C.face v z) (b i)
  have hx (i j) : B.metric (C.faceIn v z) (x i) (x j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
    refine Eq.trans ?_ (hb i j)
    rw [← hi]
    exact (metric_apply B (C.face v z) _ _).symm
  have h1 (i : Fin 4) (hi : i ≠ 0) : (x i).1 = 0 := by
    have h := hx 0 i
    rw [show x 0 = B.T (C.faceIn v z) from h₀,T_pair,if_neg hi.symm,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (B.n_pos hp).ne'
  have h0 : x 0 = B.T (C.faceIn v z) := h₀
  have h3 : x 3 = (0,V B C.U (C.faceIn v z)) := h₃
  let e (i : Fin 2) : ChartSpace := (x i.castSucc.succ).2
  have he (i : Fin 2) : ((0,e i) : ChartPoint) = x i.castSucc.succ :=
    Prod.ext (h1 _ (Fin.succ_ne_zero _)).symm rfl
  refine ⟨e,⟨fun i => ?_,fun i j => ?_⟩,?_,?_⟩
  · have h := hx 3 i.castSucc.succ
    rw [h3,← he,slice_metric] at h
    exact h.trans (if_neg (by fin_cases i <;> decide))
  · have h := hx i.castSucc.succ j.castSucc.succ
    rw [← he,← he,slice_metric,if_neg (Fin.succ_ne_zero _)] at h
    refine h.trans (if_congr ?_ rfl rfl)
    rw [Fin.succ_inj,Fin.castSucc_inj]
  · have h : 0 < (B.frame (C.faceIn v z)).det x := by
      have h := (Basis.orientation_eq_iff_det_pos _ _).mp ho.symm
      rw [frame,Basis.det_map] at h
      have hy : ⇑(pull B (C.face v z)).toLinearEquiv.symm ∘ ⇑b = x := funext fun i =>
        (dι_pull B (C.face v z) _).symm.trans (congrArg (dι (C.face v z))
          ((pull B (C.face v z)).apply_symm_apply (b i)))
      rw [hi] at h
      exact lt_of_lt_of_eq h (congrArg _ hy)
    let σ : Equiv.Perm (Fin 4) := ⟨![0,3,1,2],![0,2,3,1],by decide,by decide⟩
    have hσ : Equiv.Perm.sign σ = 1 := by decide
    have hv : ![B.T (C.faceIn v z),(0,V B C.U (C.faceIn v z)),(0,e 0),(0,e 1)] = x ∘ σ := by
      funext i
      fin_cases i
      · exact h0.symm
      · exact h3.symm
      · exact he 0
      · exact he 1
    rw [hv,AlternatingMap.map_perm,hσ,one_smul]
    exact h
  · refine (C.curvatureSizes_slab v hs hz hb h₀ h₃).trans
      (congrArg (slabSizes B _ _) (funext fun j => (he j).symm))

end Curvature.Optical.FixedFace.Charts
