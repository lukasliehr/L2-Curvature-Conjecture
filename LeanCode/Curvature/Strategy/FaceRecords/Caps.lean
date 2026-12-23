import Curvature.Strategy.FaceRecords.Energies

/-!
# Initial cap norms of the signed faces of a prefix

For `st:fd152-4:traces`. The area of the initial section of a signed face is the area of the plane
metric of a transported chart. On the graph labels the two cap norms of `Bb` and `Bb - bν` are
terms of the incoming row of the cap bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

attribute [local instance] Curvature.Time.Domain.charts Curvature.Time.Domain.manifold

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (Bb)
open Heat (Profiles)
open Heat.Plane (X)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.FixedFace (form_scalar)
open Optical.InitialCap (areaNorm)
open Optical.Lapse (Framed UniformProduct slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.RaySup (strip)
open Parabolic (spatialDeriv)

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} {c : Extension.Classical.Choices} {A₁ : Extension.Classical.Setup c}
    {p : Parameters A₁} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z} {Λ K₀ : ℝ}

namespace AngularRecord

variable (R : AngularRecord I K₀) (hc : Compared I.toFramed Λ) {σ : Sign} {θ : Sphere}

section Area
variable {C : FaceChart I.transported σ θ} {K₁ : ℝ} (hK₁ : 1 ≤ K₁) (hC : C.Comparison K₁) {v : ℝ}

local notation "𝓒" => R.signedChart hc C hK₁ hC v

/-- The metric of the initial section in the labels of a transported chart. -/
theorem cap_metric {K' : ℝ} (hK : K₁ ≤ K') (h₂ : 2 ≤ K') (y : X) :
    (((𝓒).traces hK h₂).plane.P 0).g y = (C.capPlane hK₁ hC v).g y := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun w' => ?_
  have hx : ((0:ℝ),y) ∈ strip S := ⟨zero_time I.transported,mem_univ y⟩
  have ht (w : X) : dι (C.point v (0,y)) ((𝓒).E (0,y) w) =
      (0,spatialDeriv C.X (0,(v,y)) (0,w)) := by
    have h₁ : dι (C.point v (0,y)) ((𝓒).E (0,y) w) =
        fderivWithin ℝ (C.face v) (strip S) (0,y) (0,w) := C.point_deriv v hx (0,w)
    refine h₁.trans ((C.face_deriv v hx 0 w).trans (Prod.ext rfl ?_))
    exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
  have h₁ := (𝓒).plane_metric hK h₂ hx w w'
  have h₃ : (I.uniform hc).field (C.point v (0,y)) ((𝓒).E (0,y) w) ((𝓒).E (0,y) w') =
      I.metric (incl (C.point v (0,y))) (dι (C.point v (0,y)) ((𝓒).E (0,y) w))
        (dι (C.point v (0,y)) ((𝓒).E (0,y) w')) := rfl
  refine (h₁.trans h₃).trans ?_
  rw [ht,ht,C.incl_point v hx]
  rw [Lapse.Fields.metric_apply]
  refine (congrArg (· + _) ((congrArg (· * (0:ℝ)) (mul_zero _)).trans (mul_zero _))).trans
    ((zero_add _).trans ?_)
  rfl

/-- Norms over the initial section of a signed face are norms for the plane metric of the cap. -/
theorem cap_norm (f : I.times × Space → ℝ) (q : ℝ≥0∞) :
    eLpNorm f q ((R.signedFaces hc).area σ θ v 0) =
      eLpNorm (fun y => f (C.point v (0,y))) q (C.capPlane hK₁ hC v).μ := by
  have hK : K₁ ≤ max K₁ 2 := le_max_left _ _
  have h₂ : (2:ℝ) ≤ max K₁ 2 := le_max_right _ _
  have hg := funext (R.cap_metric hc hK₁ hC (v := v) hK h₂)
  have hm : ((𝓒).traces hK h₂).plane.area 0 = (C.capPlane hK₁ hC v).μ := by
    have hρ : (((𝓒).traces hK h₂).plane.P 0).ρ = (C.capPlane hK₁ hC v).ρ := funext fun y =>
      congrArg (fun g : Chart.Form X => √(Matrix.of fun i j : Fin 2 =>
        g (Sobolev.axis i) (Sobolev.axis j)).det) (congrFun hg y)
    exact congrArg (fun ρ : X → ℝ =>
      (volume : Measure X).withDensity fun x => ENNReal.ofReal (ρ x)) hρ
  rw [← hm]
  exact (𝓒).section_norm hK h₂ (zero_time I.transported) f q

end Area

section Fields
variable {C : FaceChart I.transported σ θ} {v a K : ℝ} {ha : a ∈ Icc (0:ℝ) 1}
    {hm : (1 + 2 * √2) * z.m ≤ a} {F : FixedFace.Charts (I.lapseData hc ha hm) K}
    (H : I.FaceLink hc ha hm C F v)
include H

/-- The derivative `Bb` of the null lapse of a signed face is the one of the transported phase. -/
theorem link_Bb (q : I.times × Space) :
    mvfderiv A ((R.signedFaces hc).b σ θ) q ((R.signedFaces hc).B σ θ q) =
      Bb (I.transported.phase σ) (incl q) θ := by
  have hp : incl q ∈ slab S := Framed.incl_slab q
  have he : (R.signedFaces hc).b σ θ = FixedFace.b (I.lapseData hc ha hm) F.U ∘ incl :=
    funext fun q => by
      refine (R.link_b hc σ θ q).trans ?_
      rw [Function.comp_apply,H.phase_eq]
      exact (I.lapse_b hc ha hm (Framed.incl_slab q)).symm
  have hd : DifferentiableWithinAt ℝ (FixedFace.b (I.lapseData hc ha hm) F.U) (slab S) (incl q) :=
    (F.b_contDiff _ hp).differentiableWithinAt (by simp)
  have h₁ : dι q ((R.signedFaces hc).B σ θ q) =
      FixedFace.Lbar (I.lapseData hc ha hm) F.U (incl q) := by
    rw [R.link_B hc σ θ q,← chart_V hc σ θ ha hm F H.phase_eq q]
    rfl
  have h₂ : Bb (I.transported.phase σ) (incl q) θ = F.incomingLapse (incl q) :=
    H.opposite.incoming hp
  rw [he,h₂]
  refine (I.slabMetric.restrict_deriv hd _).trans ?_
  rw [h₁]
  rfl

/-- The function `Bb - bν` of a signed face. -/
theorem link_qb (q : I.times × Space) : (R.signedFaces hc).qb σ θ q =
    Bb (I.transported.phase σ) (incl q) θ -
      I.transported.b σ (incl q) θ * ((I.transported.phase σ).jet (incl q) θ).nu := by
  have hn : (R.signedFaces hc).nu σ θ q = ((I.transported.phase σ).jet (incl q) θ).nu :=
    (R.link_nu hc σ θ ha hm F H.phase_eq q).trans (H.opposite.nu (Framed.incl_slab q)).symm
  rw [SignedFaces.qb,R.link_Bb hc H,R.link_b,hn]

end Fields

section Rows
variable {L : I.Labels hc} {v a K : ℝ} {ha : a ∈ Icc (0:ℝ) 1} {hm : (1 + 2 * √2) * z.m ≤ a}
    {F : FixedFace.Charts (I.lapseData hc ha hm) K} (H : I.FaceLink hc ha hm (L.graphChart σ θ) F v)
    {K₁ : ℝ} (hK₁ : 1 ≤ K₁) (hC : (L.graphChart σ θ).Comparison K₁) {pr : Profiles} {a₀ C₀ : ℝ}
    (B : CapBounds L.toLabelCharts pr a₀ C₀)
include H hK₁ hC

omit H in
/-- A cap norm of a function with a representative on the initial slice. -/
theorem cap_scalar {f : I.times × Space → ℝ} {G : Space → ℝ}
    (hf : ∀ (q : I.times × Space) (x : Space), incl q = (0,x) → f q = G x) (q : ℝ≥0∞) :
    eLpNorm f q ((R.signedFaces hc).area σ θ v 0) =
      areaNorm ((L.graphChart σ θ).capPlane hK₁ hC v) q ((L.capSection σ θ v).scalar G) := by
  rw [R.cap_norm hc hK₁ hC f q,areaNorm]
  refine eLpNorm_congr_norm_ae (.of_forall fun y => ?_)
  have hi : incl ((L.graphChart σ θ).point v (0,y)) = (0,(L.capSection σ θ v).X y) :=
    ((L.graphChart σ θ).incl_point v ⟨zero_time I.transported,mem_univ y⟩).trans
      (Prod.ext rfl (L.capSection_X σ θ v y).symm)
  have hn := Tensor.metricNorm_scalar (((L.graphChart σ θ).capPlane hK₁ hC v).riemannian.flat y)
    ((L.capSection σ θ v).scalar G y)
  rw [hf _ _ hi,hn,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
  exact congrArg abs ((Tensor.scalarEquiv X).apply_symm_apply _).symm

include B

/-- **The two cap norms.** They are bounded by the incoming row of the cap bounds. -/
theorem cap_incoming :
    eLpNorm (fun p => mvfderiv A ((R.signedFaces hc).b σ θ) p ((R.signedFaces hc).B σ θ p)) 2
        ((R.signedFaces hc).area σ θ v 0) +
      eLpNorm ((R.signedFaces hc).qb σ θ) 4 ((R.signedFaces hc).area σ θ v 0) ≤
        ENNReal.ofReal (C₀*a₀) := by
  have h := (B.rows σ θ v ((L.graphChart σ θ).capPlane hK₁ hC v)
    ((L.graphChart σ θ).capPlane_matrix hK₁ hC v)).incoming
  have h₁ := R.cap_scalar hc hK₁ hC (v := v)
    (f := fun p => mvfderiv A ((R.signedFaces hc).b σ θ) p ((R.signedFaces hc).B σ θ p))
    (G := (capArrays I.transported σ).H θ) (fun q x hq => by rw [R.link_Bb hc H,hq]; rfl) 2
  have h₂ := R.cap_scalar hc hK₁ hC (v := v) (f := (R.signedFaces hc).qb σ θ)
    (G := fun x => (capArrays I.transported σ).H θ x -
      (capArrays I.transported σ).b θ x * (capArrays I.transported σ).nu θ x)
    (fun q x hq => by rw [R.link_qb hc H,hq]; rfl) 4
  refine (congrArg₂ (· + ·) h₁ h₂).trans_le ?_
  refine le_trans ?_ h
  rw [capIncomingRow,add_assoc _ (areaNorm _ 2 _) (areaNorm _ 4 _)]
  exact le_add_self

end Rows

end AngularRecord

end Curvature.Strategy.Provisional
