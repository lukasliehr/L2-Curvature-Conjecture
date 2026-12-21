import Curvature.Registration.Family.Scalar.Flux
import Curvature.Registration.Family.Cylinder

/-!
# Agreement with the comparison configuration

The scalar estimates of `st:fm195-2:strip-energy` use the faces
and frame of the supplied comparison. There is no need to identify
its auxiliary chart extensions outside the original temporal slab.
All equalities include the closed spherical rims.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Temporal (Model)
open Angular (Sphere)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData Frame derivativeLength fullDerivative normalEntry projection)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) (C : Comparison I.cap.B I.G I.size)
    (i : Fin 2) (θ : Sphere) (v : ℝ) {p : Model}

theorem comparison_inside (hp : p ∈ I.cut.O) : p ∈ (I.G.capParameters I.size).K :=
  ⟨(I.cut_sub hp).1,I.O_ball hp⟩

theorem comparison_Ω : I.cut.Ω = C.setting.region.Ω :=
  I.region_eq.trans (Family.region_eq I.cap.B I.G I.size).symm

theorem comparison_frame (p : Model) (j : Slot) : I.frame.e p j = C.setting.cylinder.e j p := rfl

theorem comparison_level :
    (I.optics (i,θ,v)).level = I.cut.O ∩ (C.faces i θ v).level := by
  rw [C.face_level]
  ext p
  exact and_congr_right fun hp => (and_iff_right (I.cut_sub hp)).symm

theorem comparison_section (t : ℝ) :
    {x | (t,x) ∈ I.cut.Ω ∩ (I.optics (i,θ,v)).level} =
      (C.faces i θ v).cutSection C.setting.region t := by
  rw [I.comparison_level C i θ v,SpatialCap.Face.cutSection]
  ext x
  change _ ∧ _ ∧ _ ↔ _ ∧ (t,x) ∈ C.setting.region.Ω
  rw [← I.comparison_Ω C]
  exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,h.2.1,h.1⟩⟩

theorem comparison_L (hp : p ∈ I.cut.O) :
    (I.optics (i,θ,v)).phase.L p = (C.faces i θ v).L p := by
  apply (I.cap.R.coord_invertible (I.cut_sub hp)).injective
  exact (I.optical_push _ _ _ hp).trans (C.face_L i θ v p (I.cut_sub hp)).symm

theorem comparison_N (hp : p ∈ I.cut.O) :
    (I.optics (i,θ,v)).phase.L p - I.cut.T p = (C.faces i θ v).N p := by
  rw [I.comparison_L C i θ v hp,SpatialCap.Face.N,Family.T_eq _ _ _ (I.cut_sub hp)]
  rfl

theorem comparison_projection (hp : p ∈ I.cut.Ω) (hface : p ∈ (I.optics (i,θ,v)).level)
    (d : Model →L[ℝ] ℝ) (j : Spatial) :
    projection (I.frame.entry p ((I.optics (i,θ,v)).phase.L p))
        (fun k => d (I.frame.e p k.succ)) j =
      d ((C.faces i θ v).project p (C.setting.cylinder.e j.succ p)) := by
  let H := C.faces i θ v
  have hh : p ∈ H.inside :=
    ⟨((I.comparison_level C i θ v).le hface).2,I.comparison_inside hp.1⟩
  have he (k : Spatial) : I.frame.entry p ((I.optics (i,θ,v)).phase.L p) k =
      C.setting.cylinder.g p (H.N p) (C.setting.cylinder.e k.succ p) := by
    rw [Frame.entry,I.comparison_N C i θ v hp.1]
    rfl
  have hsum := congrArg d (C.setting.cylinder.expand hh.2 (H.spatial hh))
  simp only [map_sum,map_smul,smul_eq_mul] at hsum
  rw [projection,H.project_apply,map_sub,map_smul,smul_eq_mul]
  simp_rw [he,I.comparison_frame C p,hsum]
  rfl

variable {ι : Type*} (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

theorem comparison_deriv (hp : p ∈ I.cut.Ω) (k : ι) :
    fderivWithin ℝ (z k ∘ I.cap.R.Y) (I.G.capParameters I.size).K p =
      (I.field z hz).d k p := by
  obtain ⟨g,U,ho,hm,hg,he⟩ := I.cap.R.scalar_germ (I.cut_sub hp.1)
    (I.scalar_extension z hz k (Or.inl hp))
  have hd := Bel.ChartSmooth.derivative_eq (I.G.capParameters I.size).unique ho hg
    (he.mono (inter_subset_inter_left _ (I.G.capParameters I.size).subset))
    (I.comparison_inside hp.1) hm
  exact hd.trans (Bel.ChartSmooth.derivative_eq I.cut.unique ho hg
    (he.mono (inter_subset_inter_left _ I.cut_sub)) hp.1 hm).symm

theorem comparison_faceSq [Fintype ι] (hp : p ∈ I.cut.Ω)
    (hface : p ∈ (I.optics (i,θ,v)).level) :
    I.frame.faceSq (I.field z hz) (I.optics (i,θ,v)) p =
      ∑ k, (C.faces i θ v).length (z k ∘ I.cap.R.Y) p ^ 2 := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [SpatialCap.Face.length,I.comparison_deriv z hz hp,Real.norm_eq_abs,sq_abs]
  rw [Real.sq_sqrt (by positivity)]
  simp_rw [I.comparison_projection C i θ v hp hface,I.comparison_L C i θ v hp.1]
  rfl

end Curvature.Registration.Family.Base
