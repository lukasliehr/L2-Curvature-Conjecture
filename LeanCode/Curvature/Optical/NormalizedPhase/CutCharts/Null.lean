import Curvature.Dispersive.Phase.Null
import Curvature.Optical.NormalizedPhase.CutCharts.Sheet

/-!
# The null geometry of a level hypersurface of the phase

For Lemma `st:fd119-1:cut-charts`. The time derivative of the parametrization is nL. Its
tangent space at each point, including the caps, is the kernel of the differential of the
phase, which is `L^⊥`. The metric of a section is the restriction to `(0,w)` of the metric
of the slice in the label coordinates.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space)
open NormalData (Event Family Ψ)
open Heat.Plane (X)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model
local notation "𝓑" => 𝓘(ℝ,ℝ × X)

variable {θ : Sphere} {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}
    {Θ : ℝ × PhaseSpace θ → Space} {a : AngularBasis θ} {z r s : ℝ}

/-- `g(L,T) = -1` on the product manifold. -/
theorem Phase.family_normalized (h : Phase P U) (q : P.domain × Space) (θ : Sphere) :
    P.field q (h.family.L q θ) (normal A P.field P.clock q) = -1 := by
  rw [Product.field_apply,h.family_L,Product.normal_eq]
  exact Phase.L_T (incl_mem q) θ

/-- The covector of the generator is a positive multiple of the differential of the phase. -/
theorem Phase.family_covector (h : Phase P U) (q : P.domain × Space) (θ : Sphere)
    (v : TangentSpace A q) : P.field q (h.family.L q θ) v =
      P.b U (incl q) θ * mvfderiv A (fun q => P.lift U (q,θ)) q v := by
  rw [Product.field_apply,h.family_L,h.L_pair (incl_mem q),h.lift_deriv]

section Slice

variable (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ) {t : ℝ} (ht : t ∈ I)
include hΘ ht

/-- The differential of the phase in label coordinates is the first coordinate. -/
theorem cut_phase (h : Phase P U) (y w : ℝ × X) :
    P.dU U (t,cut Θ a (t,y)) θ (0,fderiv ℝ (fun y => cut Θ a (t,y)) y w) = w.1 := by
  have hp : ((t,cut Θ a (t,y)) : Event) ∈ P.slab := ⟨ht,mem_univ _⟩
  have hu := P.slice_deriv ((h.smooth_on θ).differentiableOn (by simp) _ hp) hp
  have hc := (((cut_smooth a hΘ).spatial ht).differentiable (by simp) y).hasFDerivAt
  have hd := HasFDerivAt.comp y (g := fun x : Space => U (t,x,θ)) hu hc
  have he : (fun x : Space => U (t,x,θ)) ∘ (fun y => cut Θ a (t,y)) = Prod.fst :=
    funext fun y => cut_value a hΘ ht y
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique hasFDerivAt_fst) w

theorem cut_deriv_surjective (y : ℝ × X) :
    Function.Surjective (fderiv ℝ (fun y => cut Θ a (t,y)) y) := by
  obtain ⟨e,he,-⟩ := cut_slice a hΘ ht
  have hi := fderiv_invertible (f := e) (g := e.symm)
    (e.contMDiff.contDiff.differentiable (by simp))
    (e.symm.contMDiff.contDiff.differentiable (by simp)) e.symm_apply_apply e.apply_symm_apply y
  rw [show ⇑e = fun y => cut Θ a (t,y) from funext he] at hi
  exact hi.surjective

end Slice

variable (h : Phase P U) (hJ : Icc r s ⊆ I)
    (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ)
    {p : ℝ × X} (hp : p ∈ strip r s) (hrs : r < s)
include h hJ hΘ hp hrs

/-- The time derivative of the parametrization is nL. -/
theorem sheet_velocity :
    mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p (1,0) =
      Curvature.lapse A P.field P.clock (P.sheet Θ a z p) •
        h.family.L (P.sheet Θ a z p) θ := by
  apply (incl_invertible (P.sheet Θ a z p)).injective
  rw [sheet_deriv hJ hΘ hp hrs,sheetIn_deriv hJ hΘ hp hrs h,map_smul,h.family_L,
    Product.lapse_eq,incl_sheet (hJ hp.1),← Phase.generator_velocity θ
      (show sheetIn Θ a z p ∈ P.slab from ⟨hJ hp.1,mem_univ _⟩)]
  refine Prod.ext rfl ?_
  change (1:ℝ) • _ + fderiv ℝ (fun y => cut Θ a (p.1,y)) (z,p.2) 0 = _
  rw [map_zero,one_smul,add_zero]

/-- The derivative on the sections of constant time. -/
theorem sheet_section (w : X) :
    dι (P.sheet Θ a z p) (mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p (0,w)) =
      (0,fderiv ℝ (fun y => cut Θ a (p.1,y)) (z,p.2) (0,w)) := by
  rw [sheet_deriv hJ hΘ hp hrs,sheetIn_deriv hJ hΘ hp hrs h,zero_smul,zero_add]

/-- The hypersurface is null with tangent space `L^⊥`, which contains L. -/
theorem sheet_tangent (v : TangentSpace A (P.sheet Θ a z p)) :
    (∃ w, mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p w = v) ↔
      P.field (P.sheet Θ a z p) (h.family.L (P.sheet Θ a z p) θ) v = 0 := by
  have ht : p.1 ∈ I := hJ hp.1
  have hs : sheetIn Θ a z p ∈ P.slab := ⟨ht,mem_univ _⟩
  have hb := (h.b_pos hs θ).ne'
  have hL (V : Event) : P.metric (sheetIn Θ a z p) (P.L U (sheetIn Θ a z p) θ) V = 0 ↔
      P.dU U (sheetIn Θ a z p) θ V = 0 := by
    rw [h.L_pair hs,mul_eq_zero,or_iff_right hb]
  have hv : P.dU U (sheetIn Θ a z p) θ (1,P.velocity U θ (sheetIn Θ a z p)) = 0 := by
    rw [Phase.generator_velocity θ hs,map_smul,h.dU_L hs,smul_zero]
  have hσ (σ : ℝ) (ξ : Space) : ((σ,ξ) : Event) =
      σ • ((1:ℝ),P.velocity U θ (sheetIn Θ a z p)) +
        (0,ξ - σ • P.velocity U θ (sheetIn Θ a z p)) := by ext1 <;> simp
  rw [Product.field_apply,h.family_L,incl_sheet ht,hL]
  constructor
  · rintro ⟨⟨σ,w⟩,rfl⟩
    rw [sheet_deriv hJ hΘ hp hrs,sheetIn_deriv hJ hΘ hp hrs h,hσ,map_add,map_smul,hv,smul_zero,
      zero_add,add_sub_cancel_left]
    exact cut_phase hΘ ht h (z,p.2) (0,w)
  · intro hz
    set V := dι (P.sheet Θ a z p) v
    obtain ⟨w,hw⟩ := cut_deriv_surjective (a := a) hΘ ht (z,p.2)
      (V.2 - V.1 • P.velocity U θ (sheetIn Θ a z p))
    have h0 : w.1 = 0 := by
      rw [← cut_phase (a := a) hΘ ht h (z,p.2) w,hw]
      have hd : P.dU U (sheetIn Θ a z p) θ
          (0,V.2 - V.1 • P.velocity U θ (sheetIn Θ a z p)) = 0 := by
        have hh := hz
        rw [show V = (V.1,V.2) from rfl,hσ,map_add,map_smul,hv,smul_zero,zero_add] at hh
        exact hh
      exact hd
    refine ⟨(V.1,w.2),(incl_invertible (P.sheet Θ a z p)).injective ?_⟩
    have hw' : ((0:ℝ),w.2) = w := Prod.ext h0.symm rfl
    rw [sheet_deriv hJ hΘ hp hrs,sheetIn_deriv hJ hΘ hp hrs h,hw',hw]
    exact Prod.ext rfl (add_sub_cancel _ _)

/-- The metric of a section is comparable to the Euclidean one. -/
theorem sheet_bounds {c C : ℝ} (hc : ∀ y Y : PhaseSpace θ,
      c * ‖Y‖^2 ≤ P.h (p.1,Θ (p.1,y)) (fderiv ℝ (fun y => Θ (p.1,y)) y Y)
        (fderiv ℝ (fun y => Θ (p.1,y)) y Y) ∧
      P.h (p.1,Θ (p.1,y)) (fderiv ℝ (fun y => Θ (p.1,y)) y Y)
        (fderiv ℝ (fun y => Θ (p.1,y)) y Y) ≤ C * ‖Y‖^2) (w : X) :
    c * ‖w‖^2 ≤ P.field (P.sheet Θ a z p)
        (mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p (0,w))
        (mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p (0,w)) ∧
      P.field (P.sheet Θ a z p)
        (mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p (0,w))
        (mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p (0,w)) ≤ C * ‖w‖^2 := by
  have hb := cut_bounds a hΘ (hJ hp.1) hc (z,p.2) (0,w)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at hb
  rw [Product.field_apply,sheet_section h hJ hΘ hp hrs,incl_sheet (hJ hp.1),P.slice_pair]
  exact hb

end Curvature.Optical.NormalizedPhase
