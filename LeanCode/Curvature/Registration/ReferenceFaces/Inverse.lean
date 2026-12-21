import Curvature.Registration.ReferenceFaces.Forward

/-!
# Inverse phase charts through both time faces

Use normal lines labelled by the desired phase chart on the leaf
through the centre. The coordinate change then fixes that entire
leaf, and preserves the clock in an open extension. Its derivative
is invertible even at a cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

theorem fixed_slice_inverse {D : Set Model} {F : Model → X} {r : ℝ} {x : X}
    (ho : IsOpen D) (hm : (r,x) ∈ D) (hc : ContDiffOn ℝ ∞ F D)
    (he : ∀ y, (r,y) ∈ D → F (r,y) = y) :
    HasSmoothLocalInverse ℝ ∞ (fun z : Model => (z.1,F z)) D (r,x) := by
  let G := fun z : Model => (z.1,F z)
  have hg : ContDiffOn ℝ ∞ G D := contDiffOn_fst.prodMk hc
  apply smoothLocalInverse_of_injective ho hm hg (by simp)
  have hd := (hc.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have hD : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ X).prod (fderiv ℝ F (r,x))) (r,x) :=
    (hasFDerivAt_fst).prodMk hd.hasFDerivAt
  have hh : F ∘ (fun y : X => (r,y)) =ᶠ[𝓝 x] id := by
    exact (show ContinuousAt (fun y : X => (r,y)) x from
      (continuous_const.prodMk continuous_id).continuousAt).eventually (ho.eventually_mem hm)
      |>.mono (fun y hy => he y hy)
  have hH : HasFDerivAt (fun y : X => (r,y)) (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hdf := hh.fderiv_eq (𝕜 := ℝ)
  rw [(hd.hasFDerivAt.comp _ hH).fderiv,fderiv_id] at hdf
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨t,v⟩ h
  rw [hD.fderiv] at h
  have ht : t = 0 := congrArg Prod.fst h
  subst t
  exact Prod.ext rfl ((DFunLike.congr_fun hdf v).symm.trans (congrArg Prod.snd h))

variable {terminal : Bool} {R : UnitSlab terminal}
    (P : UnitPhase R) (θ : Sphere)

def coordinates : R.M ≃ R.J × X where
  toFun p := (⟨R.τ p,R.slab.values p⟩,P.spatial θ p)
  invFun z := ((P.chart θ z.1).symm z.2).val
  left_inv p := by
    let r : R.J := ⟨R.τ p,R.slab.values p⟩
    let q : R.Slice r := ⟨p,rfl⟩
    change ((P.chart θ r).symm (P.spatial θ q.val)).val = q.val
    rw [P.spatial_eq θ r,(P.chart θ r).symm_apply_apply]
  right_inv := by
    rintro ⟨r,x⟩
    exact Prod.ext (Subtype.ext ((P.chart θ r).symm x).property)
      ((P.spatial_eq θ r _).trans ((P.chart θ r).apply_symm_apply x))

def parameter (z : Model) : R.M := by
  classical
  exact if h : z.1 ∈ R.J.carrier then (P.coordinates θ).symm (⟨z.1,h⟩,z.2)
    else R.cap 0

theorem parameter_eq (r : R.J) (x : X) :
    P.parameter θ (r.val,x) = ((P.chart θ r).symm x).val := by
  rw [parameter,dif_pos r.property]
  rfl

theorem unique {r : ℝ} {x : X} {p : R.M} (hr : R.τ p = r) (hx : P.spatial θ p = x) :
    P.parameter θ (r,x) = p := by
  subst r x
  rw [parameter,dif_pos (R.slab.values p)]
  exact (P.coordinates θ).symm_apply_apply _

theorem inverse_extension (r : R.J) (x : X) (a : R.M)
    (hp : P.parameter θ (r.val,x) ∈ (extChartAt A a).source) :
    ∃ (F : Model → E₄) (U : Set Model), IsOpen U ∧ (r.val,x) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ z ∈ U, z.1 ∈ R.J.carrier →
        P.parameter θ z ∈ (extChartAt A a).source ∧
        F z = extChartAt A a (P.parameter θ z) := by
  let d := (P.chart θ r).symm
  let L := R.slab.space.labelled R.slab.clock R.slab.cauchy_time d
  have hs (y : X) : L (r.val,y) = P.parameter θ (r.val,y) :=
    (R.slab.space.labelled_start R.slab.clock R.slab.cauchy_time d y).trans
      (P.parameter_eq θ r y).symm
  let χ := OpenPartialHomeomorph.refl X
  have hχ : χ ∈ maximalAtlas S ∞ X :=
    (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨contMDiffOn_id,contMDiffOn_id⟩
  have hm := (hs x).symm ▸ hp
  obtain ⟨B,hB⟩ := R.slab.space.labelled_chart R.slab.clock R.slab.cauchy_time d hχ
    r.property (show x ∈ χ.source from trivial) hm
  obtain ⟨f,U,ho,hu,hf,he⟩ := P.spatial_extension θ _ _ hp
  let D := B.D ∩ B.f ⁻¹' U
  have hd : IsOpen D := B.smooth.continuousOn.isOpen_inter_preimage B.isOpen ho
  have ha (t : ℝ) (ht : t ∈ R.J.carrier) (y : X) (hz : (t,y) ∈ B.D) :
      B.f (t,y) = extChartAt A a (L (t,y)) := B.agrees t ht y trivial hz
  have hz : (r.val,x) ∈ D := by
    refine ⟨hB,?_⟩
    rw [mem_preimage,ha _ r.property x hB,hs]
    exact hu
  let G := f ∘ B.f
  have hg : ContDiffOn ℝ ∞ G D :=
    hf.comp (B.smooth.mono inter_subset_left) inter_subset_right
  have hG (t : ℝ) (ht : t ∈ R.J.carrier) (y : X) (h : (t,y) ∈ D) :
      G (t,y) = P.spatial θ (L (t,y)) := by
    rw [show G (t,y) = f (B.f (t,y)) from rfl,ha _ ht _ h.1]
    exact he _ (B.maps _ ht _ trivial h.1) ((ha _ ht _ h.1) ▸ h.2)
  have ht (y : X) (h : (r.val,y) ∈ D) : G (r.val,y) = y := by
    rw [hG _ r.property _ h,hs,P.parameter_eq,P.spatial_eq θ r,Diffeomorph.apply_symm_apply]
  obtain ⟨e,he',hm',hs',_,hinv⟩ := fixed_slice_inverse hd hz hg ht
  have hfix : e (r.val,x) = (r.val,x) := by rw [he']; exact Prod.ext rfl (ht x hz)
  refine ⟨B.f ∘ e.symm,e.target,e.open_target,hfix ▸ e.map_source hm',
    B.smooth.comp hinv (fun z h => (hs' (e.map_target h)).1),?_⟩
  rintro ⟨t,y⟩ h hτ
  obtain ⟨⟨u,v⟩,hu',hv⟩ := e.surjOn h
  have hv' : (u,G (u,v)) = (t,y) := by rw [he'] at hv; exact hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv'
  have hu := hs' hu'
  have heq : P.parameter θ (u,G (u,v)) = L (u,v) :=
    P.unique θ (R.slab.space.trajectory_level R.slab.clock R.slab.cauchy_time _ hτ)
      (hG _ hτ _ hu).symm
  rw [heq,Function.comp_apply,← hv,e.left_inv hu']
  exact ⟨B.maps _ hτ _ trivial hu.1,ha _ hτ _ hu.1⟩

end Curvature.Registration.UnitPhase
