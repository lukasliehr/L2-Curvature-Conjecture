import Curvature.Registration.Family.Member
import Curvature.Registration.Family.Geometry.Cone
import Curvature.ScalarRegion.Energy
import Curvature.ScalarRegion.Setting

/-!
# The scalar domain of one member

Lemma `st:fm195-2:strip-energy`. Use the original reference manifold,
the closed region in the actual normal labels and the open spatial
ball of the upper graph. The signed clock runs from minus one to zero.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4

namespace UnitSlab

variable (R : UnitSlab true)

def normalReadout (p : R.M) : Model := (R.τ p,R.P p)

theorem normalReadout_Y {p : Model} (hp : p ∈ SpatialCap.slab) :
    R.normalReadout (R.Y p) = p :=
  Prod.ext (R.Y_time hp.1 p.2) (R.product_left ⟨p.1,hp.1⟩ p.2)

theorem Y_normalReadout (p : R.M) : R.Y (R.normalReadout p) = p := R.product_right p

theorem normalReadout_mem (p : R.M) : R.normalReadout p ∈ SpatialCap.slab :=
  ⟨R.slab.values p,trivial⟩

theorem normalReadout_smooth : ContMDiff L 𝓘(ℝ,Model) ∞ R.normalReadout :=
  R.slab.clock_smooth.prodMk_space R.readout.2

theorem Y_injective : InjOn R.Y SpatialCap.slab :=
  fun _ hx _ hy he => (R.normalReadout_Y hx).symm.trans
    ((congrArg R.normalReadout he).trans (R.normalReadout_Y hy))

theorem Y_continuous : ContinuousOn R.Y SpatialCap.slab := R.Y_smooth.continuousOn

def normalHomeomorph : R.M ≃ₜ SpatialCap.slab where
  toFun p := ⟨R.normalReadout p,R.normalReadout_mem p⟩
  invFun z := R.Y z.val
  left_inv := R.Y_normalReadout
  right_inv z := Subtype.ext (R.normalReadout_Y z.property)
  continuous_toFun := R.normalReadout_smooth.continuous.subtype_mk _
  continuous_invFun := continuousOn_iff_continuous_restrict.mp R.Y_continuous

theorem normalReadout_embedding : MeasurableEmbedding R.normalReadout :=
  (MeasurableEmbedding.subtype_coe (show MeasurableSet SpatialCap.slab from
    measurableSet_Icc.prod MeasurableSet.univ)).comp R.normalHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem Y_preimage {D : Set Model} (hd : D ⊆ SpatialCap.slab) :
    R.normalReadout ⁻¹' D = R.Y '' D := by
  ext p
  exact ⟨fun hp => ⟨_,hp,R.Y_normalReadout p⟩,by
    rintro ⟨z,hz,rfl⟩
    rw [mem_preimage,R.normalReadout_Y (hd hz)]
    exact hz⟩

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

def cylinder : ScalarRegion.Cylinder where
  start := -(F.ℓ W.d)
  last := 0
  radius := F.R₁
  outer := F.RU
  speed := F.cb
  width := neg_neg_of_pos I.G.length.1
  strict := F.middle
  positive := F.cb_pos
  remains t ht := by
    rw [sub_neg_eq_add]
    exact (half_pos (add_pos F.R₁_pos F.pos)).trans_le (I.G.radius_bounds ht).1

theorem O_sub : I.cylinder.O ⊆ SpatialCap.slab := by
  intro z hz
  have hh : -(F.C * W.d) ≤ z.1 := hz.2.1
  exact ⟨⟨by linarith [I.G.length.2],hz.2.2⟩,trivial⟩

theorem O_ball {z : Model} (hz : z ∈ I.cylinder.O) : z.2 ∈ ball (0 : X) F.R₂ :=
  ball_subset_ball (F.outer.trans F.margin).le hz.1

theorem O_radius (t : ℝ) : I.cylinder.r t = F.radius W.d t := by
  change F.R₁ - F.cb * (t - -F.ℓ W.d) = _
  rw [sub_neg_eq_add]
  rfl

theorem Ω_sub : I.G.Ω ⊆ I.cylinder.O := by
  intro z hz
  have ht : z.1 ∈ Icc (-(F.ℓ W.d)) 0 := ⟨hz.1,hz.2.1.2⟩
  exact ⟨mem_ball_zero_iff.mpr ((hz.2.2.trans (I.G.radius_bounds ht).2).trans_lt F.middle),ht⟩

theorem ΓU_sub : I.G.ΓU ⊆ I.cylinder.O := by
  rintro _ ⟨x,hx,rfl⟩
  have ht := I.G.height ((mem_ball_zero_iff.mp hx).trans (F.outer.trans F.margin)).le
  exact ⟨hx,ht.1,ht.2.le⟩

def D := I.cap.R.Y '' I.G.Ω

theorem compactD : IsCompact I.D :=
  I.G.compact.image_of_continuousOn (I.cap.R.Y_continuous.mono (I.Ω_sub.trans I.O_sub))

variable {ι : Type*}

def Smooth (z : ι → I.cap.R.M → ℝ) : Prop :=
  ScalarRegion.SmoothNear L (I.cap.R.Y '' (I.G.Ω ∪ I.G.ΓU)) z

theorem smoothNear {z : ι → I.cap.R.M → ℝ} (hz : I.Smooth z) :
    ScalarRegion.SmoothNear L I.D z := by
  obtain ⟨U,ho,hs,hh⟩ := hz
  exact ⟨U,ho,(image_mono subset_union_left).trans hs,hh⟩

end Family.Base
end Curvature.Registration
