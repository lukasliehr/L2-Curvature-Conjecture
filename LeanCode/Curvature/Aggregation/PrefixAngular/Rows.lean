import Curvature.Aggregation.PrefixAngular.Frame
import Curvature.Exterior.ProductFields
import Curvature.Optical.Buffer.PreparedExterior

/-!
# The curvature and the exterior rows on every slice

For `st:fd147-3:buffer`, field (4) of the prepared buffer. The observer length of the curvature is
the length of the array of its entries in the adapted frame, and (B1) bounds its `L²` norm on every
slice. The estimates of an exterior normal prefix with the Cartesian fields of the slab are the
estimates of field (4) in the intrinsic measures and lengths.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space)
open Bel (ChartPoint)
open Exterior (radius)
open Observer (OrthoFrame)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab)
open Optical.Lapse (Framed slab)
open Optical.PhaseSlab (sliceVolume)
open Parabolic.Graph (gradientLength)
open Strategy.Provisional

section Curvature
variable {S m η : ℝ} (B : Framed S)

/-- The adapted frame is orthonormal for the observer metric. -/
theorem frame_observer {p : ChartPoint} (hp : p.1 ∈ Icc 0 S) :
    OrthoFrame (PhaseSlab.observer B.product p).toBilinForm (B.frame p) := by
  have hz : p ∈ slab S := ⟨hp,mem_univ _⟩
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame B.product (p := p) hp (B.leafFrame_ortho hz)
  have h : b = B.frame p := Basis.eq_of_apply_eq fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h₀.trans (B.adapted p hz).symm
    · rw [hs j,B.leafFrame_apply hz]
      exact (B.frame_succ hz j).symm
  rwa [h] at hb

/-- The indices of a four-linear array as functions on the slots. -/
def slots : Fin 4 × Fin 4 × Fin 4 × Fin 4 ≃ (Fin 4 → Fin 4) where
  toFun a := ![a.1,a.2.1,a.2.2.1,a.2.2.2]
  invFun I := (I 0,I 1,I 2,I 3)
  left_inv _ := rfl
  right_inv I := by
    funext i
    fin_cases i <;> rfl

/-- The observer length of the curvature is the length of the array of its frame entries. -/
theorem riem_size {p : ChartPoint} (hp : p.1 ∈ Icc 0 S) :
    PhaseSlab.size B.product p (B.product.riem p) = √(∑ a, B.R a p ^ 2) := by
  refine (Real.sqrt_sq (PhaseSlab.size_nonneg _ _)).symm.trans (congrArg Real.sqrt ?_)
  rw [PhaseSlab.size_sq B.product hp (frame_observer B hp),← slots.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  refine congrArg (· ^ 2) (Eq.trans ?_ (B.product_four p _ _ _ _))
  rw [← value_curv,curv,NullCurvature.value_tensorOf]
  refine congrArg (B.product.riem p) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The curvature bound (B1) on every slice, at any size `m ≤ Kη`. -/
theorem riem_slice {K : ℝ} (hm : m ≤ K * η) (h₁ : B.mixed ⊤ 2 B.R ≤ ENNReal.ofReal m) {t : ℝ}
    (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => PhaseSlab.size B.product (t,x) (B.product.riem (t,x))) 2
      (sliceVolume B.product t) ≤ ENNReal.ofReal (K * η) := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h := slice_array_le (B := B) one_le_two (fun a => (B.R_smooth a).continuousOn)
    (fun p hp => riem_size B hp) ht
  rw [h2] at h
  exact h.trans (h₁.trans (ENNReal.ofReal_le_ofReal hm))

end Curvature

section Exterior
variable {S Λ η : ℝ} {B : BufferSlab S Λ} {q : Exterior.Parameters} {e : ℕ → ℝ}

/-- The estimates of an exterior normal prefix with starting radius eight give field (4) on the
slab. This is the converse of `BufferSlab.ExteriorBounds.normal_prefix`. -/
theorem exterior_bounds (h : Exterior.Prefix q η (B.fields e)) : B.ExteriorBounds q η e := by
  have hn (t : ℝ) : (B.fields e).lapse t = fun x => B.slab.n (t,x) :=
    funext fun x => B.fields_lapse e t x
  have hd {t : ℝ} (ht : t ∈ Icc 0 S) : (B.fields e).dt t = fun x => B.dn (t,x) :=
    funext fun x => B.fields_dt e ht x
  have hr {t : ℝ} (ht : t ∈ Icc 0 S) :
      (B.fields e).normalLapse t = fun x => B.slab.rate (t,x) B.slab.n :=
    funext fun x => B.fields_normalLapse e ht x
  have hg {t : ℝ} (ht : t ∈ Icc 0 S) (f : ℝ × Space → ℝ) :
      gradientLength ((B.fields e).spatial t) (fun x => f (t,x)) =
        fun x => B.slab.length (t,x) (B.slab.grad (t,x) f) :=
    funext fun x => B.fields_gradient e ht f x
  exact {
    six := fun t ht => by
      have h := h.input.six t ht
      rwa [B.fields_volume e ht,hn] at h
    dsix := fun t ht => by
      have h := h.six t ht
      rwa [B.fields_volume e ht,hd ht] at h
    grad := fun t ht => by
      have h := h.input.grad t ht
      rwa [B.fields_volume e ht,hn,hg ht B.slab.n] at h
    dgrad := fun t ht => by
      have h := h.grad t ht
      rwa [B.fields_volume e ht,hd ht,hg ht B.dn] at h
    energy := fun t ht => by
      have h := h.energy t ht
      rwa [B.fields_volume e ht,hr ht,hg ht fun z => B.slab.rate z B.slab.n] at h
    deviation := fun t ht => by
      have h := h.input.deviation t ht
      rwa [B.fields_volume e ht,hn] at h
    log := fun t ht => by
      have h := h.input.log t ht
      rwa [B.fields_volume e ht,show (B.fields e).logLength t = _ from
        funext fun x => B.fields_logLength e ht x] at h
    nonneg := h.input.nonneg
    slow := h.input.slow
    square := h.input.square
    initial := fun j hj m => h.input.initial j (h.inner.trans_le hj) m }

end Exterior
end Curvature.Aggregation.PrefixAngular
