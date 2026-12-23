import Curvature.Optical.PlaneEnergy.Relabel
import Curvature.Optical.SignedFaces.Tensors
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Two transported charts of one signed face

For `st:fd149-2:first-energies` and `st:fd149-2:normal-trace`. Both charts have the velocity
`nL`, which is a smooth field on the open product. By uniqueness of integral curves the change of
labels at one time is the change of labels at every time, also at the caps. It preserves the section
metrics, the lapse and the time connection, so that all seven plane energies are the same in
the two charts.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces.FaceChart

open Angular (Space Sphere planeAt)
open ClosedData (times includeInterior)
open FixedFace.Traces (openStrip openStrip_sub eqOn_strip strip_unique sectionMetric inside)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open PlaneEnergy (Relabel)
open RaySup (strip)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)
local notation "𝓒" => 𝓘(ℝ,ℝ × X)

variable {S Λ : ℝ} {D : UniformProduct S Λ} {W : SignedFaces D} {σ : Sign} {θ : Sphere}
    {v K K₂ : ℝ} (C : FaceChart W σ θ v K) (C₂ : FaceChart W σ θ v K₂) {z : ℝ × X}

/-- The velocity `nL` of the transported charts on the open product. -/
def generator (W : SignedFaces D) (σ : Sign) (θ : Sphere) (p : times 0 S × Space) :
    TangentSpace A₀ p := D.base.lapseValue p • (W.optical σ θ).L p

theorem generator_smooth : ContMDiff A₀ (ModelWithCorners.tangent A₀) ∞
    (fun p => (⟨p,generator W σ θ p⟩ : TangentBundle A₀ (times 0 S × Space))) := fun p =>
  (D.base.lapse_smooth p).smul_section
    ((W.optical σ θ).phase.smooth_L.contMDiffAt (isOpen_univ.mem_nhds (mem_univ p)))

theorem open_curve (y : X) : IsMIntegralCurveOn (I := A₀) (fun t => C.open_ D.length (t,y))
    (generator W σ θ) (Ioo 0 S) := by
  intro t ht
  have hz : ((t,y) : ℝ × X) ∈ openStrip S := ⟨ht,mem_univ y⟩
  have hd := ((C.open_smooth D.length).contMDiffAt
    (FixedFace.Traces.openStrip_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓒 (fun r : ℝ => ((r,y) : ℝ × X)) t
      (ContinuousLinearMap.inl ℝ ℝ X) := (hasFDerivAt_prodMk_left t y).hasMFDerivAt
  have h := (HasMFDerivAt.comp t hd.hasMFDerivAt hi).hasMFDerivWithinAt (s := Ioo 0 S)
  refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  have hv := (C.open_face D.length).transported (t,y) hz
  refine Eq.trans hv ?_
  exact (one_smul ℝ (generator W σ θ (C.open_ D.length (t,y)))).symm

/-- Two charts which agree at one label and one interior time agree along the whole generator. -/
theorem open_unique {y y' : X} {r : ℝ} (hr : r ∈ Ioo 0 S)
    (h : C.open_ D.length (r,y) = C₂.open_ D.length (r,y')) :
    EqOn (fun t => C.open_ D.length (t,y)) (fun t => C₂.open_ D.length (t,y')) (Ioo 0 S) :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hr
    ((generator_smooth (W := W) (σ := σ) (θ := θ)).of_le (by simp))
    (C.open_curve y) (C₂.open_curve y') h

theorem curve_unique {y y' : X} {r : ℝ} (hr : r ∈ Ioo 0 S) (h : C.Φ (r,y) = C₂.Φ (r,y')) :
    EqOn (fun t => C.Φ (t,y)) (fun t => C₂.Φ (t,y')) (Icc 0 S) := by
  have hz (x : X) : ((r,x) : ℝ × X) ∈ openStrip S := ⟨hr,mem_univ x⟩
  have ho : C.open_ D.length (r,y) = C₂.open_ D.length (r,y') := by
    have hi : includeInterior (C.open_ D.length (r,y)) =
        includeInterior (C₂.open_ D.length (r,y')) :=
      (C.open_include D.length (hz y)).trans
        ((congrArg incl h).trans (C₂.open_include D.length (hz y')).symm)
    have h₁ : (C.open_ D.length (r,y)).1.val = (C₂.open_ D.length (r,y')).1.val :=
      congrArg (fun q : Event => q.1) hi
    have h₂ : (C.open_ D.length (r,y)).2 = (C₂.open_ D.length (r,y')).2 :=
      congrArg (fun q : Event => q.2) hi
    exact Prod.ext (Subtype.ext h₁) h₂
  have hc {K : ℝ} (C : FaceChart W σ θ v K) (x : X) :
      ContinuousOn (fun t => C.Φ (t,x)) (Icc 0 S) :=
    C.smooth.continuousOn.comp (by fun_prop) fun _ ht => ⟨ht,mem_univ x⟩
  refine EqOn.of_subset_closure (fun t ht => ?_) (hc C y) (hc C₂ y') Ioo_subset_Icc_self
    (closure_Ioo D.length.ne).ge
  have he := C.open_unique C₂ hr ho ht
  have h₁ := C.open_inner D.length (z := (t,y)) ⟨ht,mem_univ y⟩
  have h₂ := C₂.open_inner D.length (z := (t,y')) ⟨ht,mem_univ y'⟩
  exact h₁.symm.trans ((congrArg D.inner he).trans h₂)

theorem half_mem (D : UniformProduct S Λ) : S/2 ∈ Ioo 0 S :=
  ⟨half_pos D.length,half_lt_self D.length⟩

/-- The change of labels between two charts of the same face. -/
def change : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) X X ∞ :=
  ((C.slab.chart (Ioo_subset_Icc_self (half_mem D))).transition
    (C₂.slab.chart (Ioo_subset_Icc_self (half_mem D)))).map

/-- The change of labels does not depend on the time. -/
theorem change_apply (hz : z ∈ strip S) : C.Φ z = C₂.Φ (z.1,C.change C₂ z.2) :=
  C.curve_unique C₂ (half_mem D)
    ((C.slab.chart (Ioo_subset_Icc_self (half_mem D))).transition_apply
      (C₂.slab.chart (Ioo_subset_Icc_self (half_mem D))) z.2).symm hz.1

theorem change_deriv (hz : z ∈ strip S) (w : X) :
    C.dΦ z (0,w) = C₂.dΦ (z.1,C.change C₂ z.2) (0,fderiv ℝ (C.change C₂) z.2 w) := by
  let φ := C.change C₂
  let m : ℝ × X → ℝ × X := Prod.map id φ
  have hm : HasFDerivWithinAt m ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ φ z.2))
      (strip S) z :=
    ((hasFDerivAt_id z.1).prodMap z (φ.contMDiff.contDiff.differentiable (by simp) z.2
      ).hasFDerivAt).hasFDerivWithinAt
  have hz' : m z ∈ strip S := ⟨hz.1,mem_univ _⟩
  have h₂ := (C₂.coords_deriv hz').comp z hm fun y hy => (⟨hy.1,mem_univ _⟩ : m y ∈ strip S)
  have h₁ := (C.coords_deriv hz).congr (fun y hy => congrArg incl (C.change_apply C₂ hy).symm)
    (congrArg incl (C.change_apply C₂ hz).symm)
  have h := (strip_unique D.length z hz).eq h₁ h₂
  exact DFunLike.congr_fun h (0,w)

/-- Label vectors correspond under the change of labels. -/
theorem change_value {R : Type*}
    (F : ∀ p : D.times × Space, TangentSpace A p → TangentSpace A p → R)
    (hz : z ∈ strip S) (w w' : X) :
    F (C.Φ z) (C.E z w) (C.E z w') = F (C₂.Φ (z.1,C.change C₂ z.2))
      (C₂.E (z.1,C.change C₂ z.2) (fderiv ℝ (C.change C₂) z.2 w))
      (C₂.E (z.1,C.change C₂ z.2) (fderiv ℝ (C.change C₂) z.2 w')) :=
  field_transport F (C.change_apply C₂ hz) (C.change_deriv C₂ hz w) (C.change_deriv C₂ hz w')

end Curvature.Optical.SignedFaces.FaceChart
