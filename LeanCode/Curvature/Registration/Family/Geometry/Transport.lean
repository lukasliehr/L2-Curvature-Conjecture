import Curvature.Registration.Family.Geometry.Basic

/-!
# Transport of the two graph normals to product coordinates

The isometric embedding and the normal product have the same
coordinate metric, including on both faces. The differential of
the embedding takes the terminal unit normal to the physical one.
The past graph normal and its pairing are transported through the
inverse frame of this same product.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

theorem UnitSlab.graph_D (R : UnitSlab true) {h : X → ℝ} {x : X} {U : Set X}
    (hd : DifferentiableAt ℝ h x) (hm : MapsTo (fun y => (h y,y)) U SpatialCap.slab)
    (hu : U ∈ 𝓝 x) (v : X) :
    mfderiv S A (R.Y ∘ fun y => (h y,y)) x v =
      R.frame (h x) x (column (fderiv ℝ h x) v) := by
  let i : X → Model := fun y => (h y,y)
  have hz : i x ∈ SpatialCap.slab := hm (mem_of_mem_nhds hu)
  have hi : HasFDerivAt i (column (fderiv ℝ h x)) x :=
    hd.hasFDerivAt.prodMk (hasFDerivAt_id _)
  have hy : MDifferentiableWithinAt D₄ A R.Y SpatialCap.slab (i x) :=
    (R.Y_smooth _ hz).mdifferentiableWithinAt (by simp)
  have hU := (uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hu).uniqueMDiffWithinAt
  have H := mfderivWithin_comp (f := i) x hy
    hi.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm hU
  rw [mfderivWithin_of_mem_nhds hu,mfderivWithin_of_mem_nhds hu,mfderiv_eq_fderiv,hi.fderiv] at H
  have he := R.frame_eq_mfderivWithin_Y hz
  exact (DFunLike.congr_fun H v).trans (DFunLike.congr_fun he.symm (column (fderiv ℝ h x) v))

namespace StripData
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {c : Choices} {s : Setup c} {D : ReferenceData s}
    {B : SignedWitness true p.M η} {q : W.Original W.b} {ψ : StripCap W B.R}
    (Z : StripData W p D B q ψ)

variable {z : Model} {x : X}

theorem domain_sub : Z.domain ⊆ SpatialCap.slab :=
  fun _ hz => ⟨Z.included hz,mem_univ _⟩

theorem coordinate_isometry (hz : z ∈ Z.domain) (u v : Model) :
    W.metric (Z.embedding.Φ z) (mfderivWithin D₄ A Z.embedding.Φ Z.domain z u)
      (mfderivWithin D₄ A Z.embedding.Φ Z.domain z v) = B.R.coordMetric z u v := by
  rw [Z.metric_pullback hz,B.R.coordMetric_apply]
  erw [B.R.frame_eq_on Z.unique Z.domain_sub hz]
  rfl

theorem coordinate_orientation (hz : z ∈ Z.domain) (u : Model) :
    W.slab.slab.orientation.future (Z.embedding.Φ z)
      (mfderivWithin D₄ A Z.embedding.Φ Z.domain z u) ↔
      B.R.C.orientation.future (B.R.Y z) (B.R.frame z.1 z.2 u) := by
  rw [Z.future_iff hz]
  erw [B.R.frame_eq_on Z.unique Z.domain_sub hz]
  rfl

theorem coordinate_cap (hx : ‖x‖ < p.R₂) :
    mfderivWithin D₄ A Z.embedding.Φ Z.domain (0,x) (B.R.coordT (0,x)) =
      normal A W.metric W.clock (Z.embedding.Φ (0,x)) := by
  have hz := Z.cap_mem hx
  have hm := Z.embedding.maps hz
  have hi : Function.Injective (mfderiv A A Z.embedding.Ψ (Z.embedding.Φ (0,x))) := by
    intro v w he
    apply W.slab.metric.nondegenerate
    ext a
    rw [Z.embedding.isometry.metric _ hm,Z.embedding.isometry.metric _ hm,he]
  apply hi
  rw [Z.differential hz,Z.embedding.normal x hx,Z.embedding.inverse _ hz]
  have h := B.R.coordT_push (Z.domain_sub hz)
  erw [B.R.frame_eq_on Z.unique Z.domain_sub hz] at h
  exact h

def coordinateNormal (x : X) :=
  (B.R.frame (Z.h x) x).inverse (Z.embedding.T₀ x)

theorem graph_velocity (hx : ‖x‖ < p.R₂) (v : X) :
    mfderiv S A (Z.embedding.Ψ ∘ Z.embedding.graphMap) x v =
      B.R.frame (Z.h x) x (column (fderiv ℝ Z.h x) v) := by
  let i : X → Model := fun y => (Z.h y,y)
  have hn := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)
  have he : Z.embedding.Ψ ∘ Z.embedding.graphMap =ᶠ[𝓝 x] B.R.Y ∘ i :=
    eventually_of_mem hn fun _ h => Z.embedding.inverse _
      (Z.graph_mem (mem_ball_zero_iff.mp h))
  have hs : MapsTo i (ball (0:X) p.R₂) SpatialCap.slab :=
    fun _ h => Z.domain_sub (Z.graph_mem (mem_ball_zero_iff.mp h))
  have hh := (Z.height_smooth.contDiffAt hn).differentiableAt (by simp)
  have H := B.R.graph_D hh hs hn v
  exact (DFunLike.congr_fun (he.mfderiv_eq (I := S) (I' := A)) v).trans H

theorem coordinate_pair (hx : ‖x‖ < p.R₂) (u v : Model) :
    B.R.coordMetric (Z.h x,x) u v =
      B.R.g (Z.embedding.Ψ (Z.embedding.graphMap x))
        (B.R.frame (Z.h x) x u) (B.R.frame (Z.h x) x v) := by
  rw [StripEmbedding.graphMap,Z.embedding.inverse _ (Z.graph_mem hx)]
  rfl

theorem coordinate_normal (hx : ‖x‖ < p.R₂) :
    let z := (Z.h x,x)
    let T := Z.coordinateNormal x
    B.R.coordMetric z T T = -1 ∧
    (∀ v, B.R.coordMetric z T (column (fderiv ℝ Z.h x) v) = 0) ∧
    B.R.coordMetric z (B.R.coordT z) T < 0 ∧
    -B.R.coordMetric z (B.R.coordT z) T ≤ 5/4 := by
  let y := Z.embedding.Ψ (Z.embedding.graphMap x)
  have hz := Z.domain_sub (Z.graph_mem hx)
  have ht : B.R.frame (Z.h x) x (Z.coordinateNormal x) = Z.embedding.T₀ x :=
    (B.R.coord_invertible hz).self_apply_inverse _
  have hn : B.R.frame (Z.h x) x (B.R.coordT (Z.h x,x)) = B.R.T y := by
    have H := B.R.coordT_push hz
    rw [show y = B.R.Y (Z.h x,x) from Z.embedding.inverse _ (Z.graph_mem hx)]
    exact H
  obtain ⟨hu,hf,ho,hb⟩ := Z.graph_normal hx
  have hm : B.R.C.orientation.future y (B.R.T y) := by
    rw [← B.R.slab.orientation_eq]
    exact B.R.slab.slab.normal_future _
  have hneg : B.R.g y (Z.embedding.T₀ x) (B.R.T y) < 0 :=
    ((DivCurl.TimeOrientation.future_iff_reference B.R.slab.metric hm _).mp hf).2
  dsimp only
  rw [Z.coordinate_pair hx,ht,Z.coordinate_pair hx,hn,ht,B.R.slab.metric.symm _ (B.R.T y)]
  refine ⟨hu,?_,hneg,hb⟩
  intro v
  rw [Z.coordinate_pair hx,ht,← Z.graph_velocity hx]
  exact ho v

theorem coordinate_graph (hx : ‖x‖ < p.R₂) (v : X) :
    pullForm (column (fderiv ℝ Z.h x)) (B.R.coordMetric (Z.h x,x)) v v =
      Z.embedding.graphMetric x v v := by
  rw [← Z.graph_metric hx,inducedField_apply,Z.graph_velocity hx]
  exact Z.coordinate_pair hx _ _

end StripData
end Curvature.Registration
