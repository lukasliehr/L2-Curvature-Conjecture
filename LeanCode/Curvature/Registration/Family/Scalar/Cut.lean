import Curvature.Registration.Family.Scalar.Basic
import Curvature.Registration.Family.Cylinder.Frame

/-!
# Scalar cut of one registered strip

For `st:fm195-2:strip-energy`, the geometry alone gives the scalar
comparison domain with its original three surfaces. The top is at
zero and the graph extends over the open ball of radius RU.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData Germ timeAxis)
local notation "L" => 𝓡∂ 4

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem cylinder_timelike {p : Model} (hp : p ∈ I.cylinder.O) :
    I.cap.R.coordMetric p timeAxis timeAxis < 0 := by
  have hm := I.O_sub hp
  rw [I.cap.R.coord_velocity hm,map_smul (I.cap.R.coordMetric p),smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,I.cap.R.coordT_unit hm,mul_neg_one,mul_neg,neg_lt_zero]
  exact mul_self_pos.mpr (lapse_pos (I.cap.R.slab.timelike _)).ne'

def cut : CutData where
  toCylinder := I.cylinder
  g := I.cap.R.coordMetric
  T := I.cap.R.coordT
  n := I.cap.R.n ∘ I.cap.R.Y
  metric _ hp := by
    obtain ⟨U,G,hu,hG,he,_⟩ := I.cap.R.coordMetric_germ (I.O_sub hp)
    exact ⟨U,G,hu,hG,he.mono (inter_subset_inter_left _ I.O_sub)⟩
  frame p hp := ⟨I.cap.R.coordFrame p,I.cap.R.coordFrame_ortho (I.O_sub hp)⟩
  timelike _ := I.cylinder_timelike
  smoothT p hp := Germ.restrict (I.cap.R.coordT_smooth p (I.O_sub hp)) I.O_sub
  smoothn p hp := Germ.restrict (I.cap.R.coordN_smooth p (I.O_sub hp)) I.O_sub
  lapse _ _ := lapse_pos (I.cap.R.slab.timelike _)
  unit _ hp := I.cap.R.coordT_unit (I.O_sub hp)
  normal _ hp := I.cap.R.coordT_pair (I.O_sub hp)
  cone _ hp _ _ := I.G.cone (I.O_sub hp)
  h := I.G.h
  smoothh := I.G.height_smooth.mono (ball_subset_ball (F.outer.trans F.margin).le)
  rangeh := by
    intro x hx
    have hh := I.G.height ((mem_ball_zero_iff.mp hx).trans (F.outer.trans F.margin)).le
    exact ⟨hh.1,hh.2.le⟩
  T₀ := I.G.T₀
  graph_unit x hx := I.G.unit x (ball_subset_ball F.outer.le hx)
  graph_future x hx := (I.cap.R.coordMetric_symm _ _ _).trans_lt
    (I.G.future x (ball_subset_ball F.outer.le hx))
  graph_ortho x hx := I.G.normal x (ball_subset_ball F.outer.le hx)
  tilt := F.Λ
  tilt_le x hx := I.G.tilt x (ball_subset_ball F.outer.le hx)

theorem cut_sub : I.cut.O ⊆ SpatialCap.slab := I.O_sub
theorem tilt_eq : I.cut.tilt = F.Λ := rfl
theorem interval_eq : I.cut.J = Icc (-(F.ℓ W.d)) 0 := rfl
theorem graph_eq : I.cut.Γ = I.G.ΓU := rfl

theorem region_eq : I.cut.Ω = I.G.Ω := by
  ext p
  have he : I.cut.r p.1 = F.radius W.d p.1 := I.O_radius p.1
  constructor
  · intro hp
    exact ⟨hp.1.2.1,⟨hp.2.1,hp.1.2.2⟩,hp.2.2.trans_eq he⟩
  · intro hp
    exact ⟨I.Ω_sub hp,hp.2.1.1,hp.2.2.trans_eq he.symm⟩

theorem D_eq : I.D = I.cap.R.Y '' I.cut.Ω := by rw [I.region_eq]; rfl

theorem image_eq :
    I.cap.R.Y '' (I.cut.Ω ∪ I.cut.Γ) = I.cap.R.Y '' (I.G.Ω ∪ I.G.ΓU) := by
  rw [I.region_eq,I.graph_eq]

theorem domain_sub : I.G.Ω ∪ I.G.ΓU ⊆ SpatialCap.slab :=
  (union_subset I.Ω_sub I.ΓU_sub).trans I.O_sub

end Curvature.Registration.Family.Base
