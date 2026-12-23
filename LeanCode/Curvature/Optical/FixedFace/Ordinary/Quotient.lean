import Curvature.Optical.FixedFace.Ordinary.Mass

/-!
# The trace free shear and the quotient `b⁻¹τ`

For `st:first-optical:fixed-ordinary:energy`. The trace free shear satisfies the hypotheses of the
section Hodge estimate. Three derivatives of `b⁻¹τ` and the transverse derivatives of τ and b are
estimated from the bounds of b and a bound of `|τ|`.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval
open Projection
open Sharp.Frame (Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝔭" => C.faceIn v z
local notation "φ" => screenFrame C v hs z

/-! ## The trace free shear -/

theorem shearFree_le (hz : z ∈ domain s) : (C.plane v hs).length (C.shearFree v) z ≤
    8 * (C.plane v hs).length (C.shear v) z :=
  (C.bound_two v hs hz fun i j => (C.trace_entries v hs hz i j).2.2.2).trans
    (by linarith only)

theorem shearFree_value (z : Base) (w w' : X) : Optical.bilinear (C.shearFree v z) w w' =
    C.shearHat (C.faceIn v z) (Projection.slope C v z w) (Projection.slope C v z w') := by
  rw [Optical.bilinear_apply,value,← Tensor.covariant_apply]
  exact C.form_faceField v (fun p => two (C.shearHat p)) z ![w,w']

theorem traceFree : (C.plane v hs).TraceFree (C.shearFree v) where
  symm z hz w w' := by
    rw [C.shearFree_value,C.shearFree_value]
    have h₁ : C.nullForm (C.faceIn v z) (Projection.slope C v z w) (Projection.slope C v z w') =
        C.nullForm (C.faceIn v z) (Projection.slope C v z w') (Projection.slope C v z w) :=
      C.chi_symm v hs hz w w'
    have h₂ := B.symmetric _ (C.faceIn_maps v hs hz) (Projection.slope C v z w)
      (Projection.slope C v z w')
    change C.nullForm _ _ _ - _ * B.g _ _ _ = C.nullForm _ _ _ - _ * B.g _ _ _
    rw [h₁,h₂]
  trace z hz := by
    have ho := C.plane_axes v hs hz
    have hl : LinearIndependent ℝ ((C.cylinder v hs).axes z) := by
      refine linearIndependent_iff'.mpr fun S c hc i hi => ?_
      have h := congrArg (fun y => ((C.plane v hs).P z.1).g z.2 ((C.cylinder v hs).axes z i) y) hc
      simpa [ho,hi] using h
    let e : Basis (Fin 2) ℝ X := basisOfLinearIndependentOfCardEqFinrank hl (by simp [X])
    have he (i) : e i = (C.cylinder v hs).axes z i := by simp [e]
    refine ((C.plane v hs).trace_ortho (C.shearFree v) z e fun i j => ?_).mpr ?_
    · rw [he,he]
      exact ho i j
    · have h (i : Fin 2) := (C.trace_entries v hs hz i i).2.1
      have ht := (C.trace_entries v hs hz 0 0).1
      simp only [C.shearFree_value,he]
      change ∑ i, C.shearHat (C.faceIn v z) (screenFrame C v hs z i) (screenFrame C v hs z i) = 0
      rw [Fin.sum_univ_two] at ht ⊢
      rw [h 0,h 1,ht]
      simp only [↓reduceIte]
      ring

/-! ## Transverse derivatives -/

/-- The function `Bτ`. -/
def incomingTrace (p : ChartPoint) : ℝ := fderivWithin ℝ C.tau (Lapse.slab S) p (Lbar B C.U p)

theorem incomingTrace_smooth : ContDiffOn ℝ ∞ C.incomingTrace (Lapse.slab S) :=
  (C.tau_smooth.fderivWithin B.unique (by simp)).clm_apply C.Lbar_contDiff

theorem incomingTrace_eq (p : ChartPoint) :
    C.incomingTrace p = C.mass p + C.deltaPlus p * C.tau p := by
  rw [incomingTrace,mass]
  ring

theorem incomingTrace_le {A : ℝ} (hz : z ∈ domain s) (hA : |C.tau 𝔭| ≤ A) :
    (C.plane v hs).length (C.onFace v C.incomingTrace) z ≤ (1+A) *
      ((C.plane v hs).length (C.onFace v C.mass) z +
        (C.plane v hs).length (C.energyField v 3) z) := by
  have h₃ : (C.plane v hs).length (C.energyField v 3) z = |C.deltaPlus 𝔭| :=
    C.length_value v hs hz C.deltaPlus
  rw [C.length_value v hs hz,C.length_value v hs hz,h₃,incomingTrace_eq]
  have h := mul_le_mul_of_nonneg_left hA (abs_nonneg (C.deltaPlus 𝔭))
  have hA' := (abs_nonneg _).trans hA
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith only [h,mul_nonneg hA' (abs_nonneg (C.mass 𝔭)),abs_nonneg (C.deltaPlus 𝔭)]

/-- The function `B b-bν`. -/
def symbol (p : ChartPoint) : ℝ := C.incomingLapse p - b B C.U p * C.deltaPlus p

theorem incomingLapse_le (hz : z ∈ domain s) :
    (C.plane v hs).length (C.onFace v C.incomingLapse) z ≤ (1+√K) *
      ((C.plane v hs).length (C.onFace v C.symbol) z +
        (C.plane v hs).length (C.energyField v 3) z) := by
  have h₃ : (C.plane v hs).length (C.energyField v 3) z = |C.deltaPlus 𝔭| :=
    C.length_value v hs hz C.deltaPlus
  have he : C.incomingLapse 𝔭 = C.symbol 𝔭 + b B C.U 𝔭 * C.deltaPlus 𝔭 := by
    rw [symbol]
    ring
  rw [C.length_value v hs hz,C.length_value v hs hz,h₃,he]
  have h := mul_le_mul_of_nonneg_right (C.b_abs v hs hz) (abs_nonneg (C.deltaPlus 𝔭))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith only [h,mul_nonneg (Real.sqrt_nonneg K) (abs_nonneg (C.symbol 𝔭)),
    abs_nonneg (C.deltaPlus 𝔭)]

theorem symbol_cap_le (hz : z ∈ domain s) :
    (C.plane v hs).length (C.onFace v C.symbol) z ≤ (1+√K) *
      ((C.plane v hs).length (C.onFace v C.incomingLapse) z +
        (C.plane v hs).length (C.energyField v 3) z) := by
  have h₃ : (C.plane v hs).length (C.energyField v 3) z = |C.deltaPlus 𝔭| :=
    C.length_value v hs hz C.deltaPlus
  rw [C.length_value v hs hz,C.length_value v hs hz,h₃,symbol]
  have h := mul_le_mul_of_nonneg_right (C.b_abs v hs hz) (abs_nonneg (C.deltaPlus 𝔭))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith only [h,mul_nonneg (Real.sqrt_nonneg K) (abs_nonneg (C.incomingLapse 𝔭)),
    abs_nonneg (C.deltaPlus 𝔭)]

/-! ## The quotient `b⁻¹τ` -/

/-- The function `b⁻¹τ`. -/
def quotient (p : ChartPoint) : ℝ := (b B C.U p)⁻¹ * C.tau p

theorem quotient_smooth : ContDiffOn ℝ ∞ C.quotient (Lapse.slab S) :=
  (C.b_contDiff.inv fun _ hp => (C.b_pos hp).ne').mul C.tau_smooth

theorem quotient_derivative {p : ChartPoint} (hp : p ∈ Lapse.slab S) (Y : ChartPoint) :
    fderivWithin ℝ C.quotient (Lapse.slab S) p Y =
      (b B C.U p)⁻¹ * fderivWithin ℝ C.tau (Lapse.slab S) p Y -
        (b B C.U p)⁻¹ ^ 2 * C.tau p * fderivWithin ℝ (b B C.U) (Lapse.slab S) p Y := by
  have hb := ((C.b_contDiff.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  have ht := ((C.tau_smooth.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  have hi := ((hasDerivAt_inv (C.b_pos hp).ne').comp_hasFDerivWithinAt p hb).mul ht
  have he := hi.fderivWithin (B.unique p hp)
  refine (DFunLike.congr_fun he Y).trans ?_
  simp only [add_apply,smul_apply,smul_eq_mul,comp_apply]
  rw [inv_pow]
  ring

include hs in
theorem quotient_bound {A : ℝ} (hz : z ∈ domain s) (hA : |C.tau 𝔭| ≤ A) (Y : ChartPoint) :
    |fderivWithin ℝ C.quotient (Lapse.slab S) 𝔭 Y| ≤
      √K * |fderivWithin ℝ C.tau (Lapse.slab S) 𝔭 Y| +
        √K ^ 2 * A * |fderivWithin ℝ (b B C.U) (Lapse.slab S) 𝔭 Y| := by
  have hp := C.faceIn_maps v hs hz
  have hb : |(b B C.U 𝔭)⁻¹| ≤ √K := by
    rw [abs_of_pos (inv_pos.mpr (C.b_pos hp))]
    exact inv_le_of_inv_le₀ ((C.b_pos hp).trans_le (C.b_bounds hp).2) (C.b_bounds hp).1
  rw [C.quotient_derivative hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_pow]
  gcongr

end Curvature.Optical.FixedFace.Charts
