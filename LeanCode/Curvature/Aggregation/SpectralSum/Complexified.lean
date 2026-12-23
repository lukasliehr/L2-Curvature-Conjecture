import Curvature.Aggregation.AssembledError.Covector

/-!
# Complexified spatial vectors

For Definition `st:fd147-1:operators`. A complexified spatial vector is given by its Cartesian
components in `ℂ³`. Its length for the complexified slice metric is the length of the covector
`v ↦ g^ℂ(X,v)`, hence `|X|² = ∑_k |g^ℂ(X,E_k)|²` in every orthonormal frame of the slice, and
`|zN| = |z| |N|` for a complex number `z` and a real vector `N`.
-/

open Module Set
noncomputable section

namespace Curvature.Aggregation.SpectralSum

open Angular (Space)
open AssembledError (covLength_nonneg spatialLength spatialLength_frame)
open Observer (OrthoFrame)
open Optical.AngularGeometry
open Optical.Buffer (SliceFrame)
open Optical.PhaseSlab (exists_slice_frame)

/-- The complexified spatial vectors, in Cartesian components. -/
abbrev CSpace := EuclideanSpace ℂ (Fin 3)

/-- The complexified vector `zN` with a complex number `z` and a real vector `N`. -/
def scaled (z : ℂ) (v : Space) : CSpace := WithLp.toLp 2 fun i => z * (v i : ℂ)

theorem scaled_apply (z : ℂ) (v : Space) (i : Fin 3) : scaled z v i = z * (v i : ℂ) := rfl

/-- The Cartesian components. -/
def coordC (i : Fin 3) : CSpace →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 3 => ℂ) i

theorem coordC_apply (i : Fin 3) (X : CSpace) : coordC i X = X i := rfl

/-- The Cartesian unit vectors. -/
abbrev unitVec (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem sum_unitVec (v : Space) : ∑ i, v i • unitVec i = v := by
  ext j
  simp [Finset.sum_apply,unitVec,Pi.single_apply]

variable {J : Time.Domain} (D : NormalSlab J Space Space) {x : ℝ × Space}

/-- The covector `v ↦ g^ℂ(X,v)` of a complexified vector. -/
def lowerC (x : ℝ × Space) (X : CSpace) : Space →L[ℝ] ℂ :=
  ∑ i, X i • Complex.ofRealCLM.comp (D.slice x (unitVec i))

theorem lowerC_apply (X : CSpace) (v : Space) :
    lowerC D x X v = ∑ i, X i * (D.slice x (unitVec i) v : ℂ) := by
  rw [lowerC,sum_apply]
  rfl

theorem lowerC_scaled (z : ℂ) (w v : Space) :
    lowerC D x (scaled z w) v = z * (D.slice x w v : ℂ) := by
  have h : D.slice x w v = ∑ i, w i * D.slice x (unitVec i) v := by
    conv_lhs => rw [← sum_unitVec w]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  rw [lowerC_apply,h,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaled_apply,Complex.ofReal_mul,mul_assoc]

/-- The length of a complexified vector for the Hermitian extension of the slice metric. -/
def vecLength (x : ℝ × Space) (X : CSpace) : ℝ := spatialLength D x (lowerC D x X)

theorem vecLength_nonneg (X : CSpace) : 0 ≤ vecLength D x X := covLength_nonneg D x _

section Point

variable {D} (hx : x.1 ∈ J.carrier)
include hx

/-- `|X|² = ∑_k |g^ℂ(X,E_k)|²` in an adapted frame. -/
theorem vecLength_frame (F : SliceFrame D) (X : CSpace) :
    vecLength D x X ^ 2 = ∑ k, ‖lowerC D x X (F.E k x)‖ ^ 2 := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hx
  rw [vecLength,spatialLength_frame hx ho]
  simp only [hc]

/-- `|zN|² = |z|² g(N,N)`. -/
theorem vecLength_scaled (z : ℂ) (v : Space) :
    vecLength D x (scaled z v) ^ 2 = ‖z‖ ^ 2 * D.slice x v v := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hx
  rw [vecLength,spatialLength_frame hx hc]
  have h : D.slice x v v = ∑ i, D.slice x v (c i) ^ 2 := by
    refine (hc.squared v).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hc.coord v i]
    rfl
  rw [h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lowerC_scaled,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Point

end Curvature.Aggregation.SpectralSum
