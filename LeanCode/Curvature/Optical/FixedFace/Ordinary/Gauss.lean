import Curvature.Measure.ChartDensity.Induced
import Curvature.Optical.FixedFace.Ordinary.Orientation
import Curvature.Optical.PlaneEnergy.Hodge.Smooth

/-!
# The Gauss row on the face sections

For `st:first-optical:fixed-ordinary:energy`. The chart `y ↦ Φ_t(v,y)` is a smooth isometry of the
plane with the section metric onto the embedded level of the signed phase. The Gauss curvature of
the level in the signed rows is therefore the curvature of the plane energy.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open Projection

local notation "𝓢" => 𝓘(ℝ,ChartSpace)
local notation "𝓟" => 𝓘(ℝ,X)

set_option backward.isDefEq.respectTransparency false in
/-- A map into an embedded surface is smooth when it is smooth into the ambient space. -/
theorem lift_smooth {A : Set ChartSpace} (h : IsEmbeddedSlice (V := ChartSpace) ℝ X A) {f : X → A}
    (hf : ContDiff ℝ ∞ fun x => (f x : ChartSpace)) :
    letI := h.charted
    ContMDiff 𝓟 𝓟 ∞ f := by
  letI := h.charted
  letI := h.manifold
  intro x
  let A' := (h.2 (f x) (f x).property).choose
  have hp : f x ∈ A'.source := (h.2 (f x) (f x).property).choose_spec
  let χ := A'.coordinates (f x)
  have hc : χ ∈ maximalAtlas 𝓟 ∞ A :=
    subset_maximalAtlas (show χ ∈ atlas X A from ⟨A',f x,rfl⟩)
  have hg : ContMDiffAt 𝓟 𝓢 ∞ (A'.chart ∘ fun x => (f x : ChartSpace)) x :=
    (contMDiffAt_of_mem_maximalAtlas A'.smooth hp).comp x hf.contDiffAt.contMDiffAt
  have ht : ContMDiffAt 𝓟 𝓟 ∞ (χ ∘ f) x := A'.project_smooth.contMDiff.contMDiffAt.comp x hg
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hc (χ.map_source hp)
  refine (hi.comp x ht).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.eventually
    (A'.chart.open_source.eventually_mem hp)] with y hy
  exact (χ.left_inv hy).symm

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

/-- The section chart as a map onto the level of the signed phase. -/
def onLevel (t : times B.times) (y : X) : (C.signed.cutLevel t).level (-v) :=
  ⟨C.Φ t (v,y),mem_univ _,by
    have ht : (t : ℝ) ∈ Icc 0 S := interior_subset t.property
    exact congrArg Neg.neg (C.level t ht (v,y))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Gauss curvature of the signed level is the curvature of the section metric. -/
theorem level_gauss {t : times B.times} (ht : (t : ℝ) ∈ Icc 0 s) (y : X) :
    letI := ((C.signed.cutLevel t).embedded (-v)).charted
    letI := ((C.signed.cutLevel t).embedded (-v)).manifold
    ((C.signed.cutLevel t).riemannian (-v)).scalar (C.onLevel v t y) / 2 =
      (C.plane v hs).gauss (t,y) := by
  letI := ((C.signed.cutLevel t).embedded (-v)).charted
  letI := ((C.signed.cutLevel t).embedded (-v)).manifold
  have hF : ContDiff ℝ ∞ fun y => C.Φ t (v,y) :=
    (C.Φ t).contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hm : ContMDiff 𝓟 𝓟 ∞ (C.onLevel v t) :=
    lift_smooth ((C.signed.cutLevel t).embedded (-v)) hF
  have hi (y : X) (u : X) : (C.signed.cutLevel t).inclusion (C.onLevel v t y)
      (mfderiv 𝓟 𝓟 (C.onLevel v t) y u) = fderiv ℝ (C.Φ t) (v,y) (0,u) := by
    have h₁ := mfderiv_comp y
      (((C.signed.cutLevel t).embedded (-v)).inclusion_smooth.mdifferentiable
        (by simp) (C.onLevel v t y)) (hm.mdifferentiable (by simp) y)
    have h₂ : mfderiv 𝓟 𝓢 ((Subtype.val : (C.signed.cutLevel t).level (-v) → ChartSpace) ∘
        C.onLevel v t) y = fderiv ℝ (fun y => C.Φ t (v,y)) y := mfderiv_eq_fderiv
    have h₃ := ((C.Φ t).contMDiff.contDiff.differentiable (by simp) (v,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const v y).prodMk (hasFDerivAt_id y))
    refine (DFunLike.congr_fun h₁ u).symm.trans ?_
    rw [h₂]
    exact DFunLike.congr_fun h₃.fderiv u
  refine congrArg (· / 2) (SmoothMetric.scalar_map
    ((C.plane v hs).P t).riemannian.toSmoothMetric
    ((C.signed.cutLevel t).riemannian (-v)).toSmoothMetric (hm.mdifferentiable (by simp))
    (chartExtensions_of_smooth hm) rfl (fun y u w => ?_) y).symm
  have hg : ((C.plane v hs).P t).g y = C.gamma v (t,y) := C.sections_eq v hs ht y
  refine (DFunLike.congr_fun (DFunLike.congr_fun hg u) w).trans
    ((C.gamma_apply v (t,y) u w).trans ?_)
  refine Eq.trans ?_ ((C.signed.cutLevel t).γ_apply (C.onLevel v t y) _ _).symm
  rw [hi,hi]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem scalar_level {t : times B.times} (ht : (t : ℝ) ∈ Icc 0 s) (y : X) {c : ℝ}
    (hc : c = -v) (x : (C.signed.cutLevel t).level c) (hx : (x : ChartSpace) = C.Φ t (v,y)) :
    letI := ((C.signed.cutLevel t).embedded c).charted
    letI := ((C.signed.cutLevel t).embedded c).manifold
    ((C.signed.cutLevel t).riemannian c).scalar x / 2 = (C.plane v hs).gauss (t,y) := by
  subst hc
  rw [show x = C.onLevel v t y from Subtype.ext hx]
  exact C.level_gauss v hs ht y

include hs in
/-- The points of the face over the open time interval as points of the open slab. -/
theorem exists_interior (hz : z.1 ∈ Ioo 0 s) : ∃ q : Interior B, slabPoint q = C.faceIn v z ∧
    q.2 = C.Φ q.1 (v,z.2) ∧ (q.1 : ℝ) = z.1 := by
  have ht : z.1 ∈ interior (Icc 0 S) := by
    rw [interior_Icc]
    exact ⟨hz.1,hz.2.trans_le hs.2⟩
  exact ⟨(⟨z.1,ht⟩,C.Φ z.1 (v,z.2)),rfl,rfl,rfl⟩

/-- The Gauss row at the interior points of the face. -/
theorem row_gauss {q : Interior B} (hq : slabPoint q = C.faceIn v z) (ht : z.1 ∈ Icc 0 s)
    {f : Fin 2 → ChartSpace} (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f) :
    (C.plane v hs).gauss z = -C.rhoValue (slabPoint q) -
      C.tau (slabPoint q) * (∑ l, C.incomingForm (slabPoint q) (f l) (f l)) / 4 +
        (∑ i, ∑ j, C.shearHat (slabPoint q) (f i) (f j) *
          (C.incomingForm (slabPoint q) (f i) (f j) -
            (∑ l, C.incomingForm (slabPoint q) (f l) (f l)) / 2 *
              (if i = j then 1 else 0))) / 2 := by
  have h₁ : (q.1 : ℝ) = z.1 := congrArg Prod.fst hq
  have h₂ : q.2 = C.Φ q.1 (v,z.2) := (congrArg Prod.snd hq).trans (by rw [h₁]; rfl)
  have hU : -C.signed.U q = -v := by
    refine congrArg Neg.neg ((congrArg C.U hq).trans ?_)
    exact C.level z.1 ⟨ht.1,ht.2.trans hs.2⟩ (v,z.2)
  have h := C.signed.gauss_row C.orientation (mem_univ q)
  have hg : C.signed.gaussCurvature (mem_univ q) = (C.plane v hs).gauss z := by
    refine (scalar_level C v hs (by rw [h₁]; exact ht) z.2 hU (C.signed.cutPoint (mem_univ q))
      h₂).trans ?_
    rw [h₁]
  rw [hg,signed_rho,signed_tau,(C.shears_on_pair q hf 0 0).2.2,C.form_pair q hf] at h
  simp only [(C.shears_on_pair q hf _ _).1,(C.shears_on_pair q hf _ _).2.1] at h
  exact h

end Charts
end Curvature.Optical.FixedFace
