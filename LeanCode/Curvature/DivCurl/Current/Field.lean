import Curvature.DivCurl.Components.Current
import Curvature.DivCurl.CurrentAlgebra
import Curvature.Tensor.Vector
import Curvature.Tensor.Derivative.Rules

/-!
# The div–curl current as a tangent field

Part 20, Corollary 135.9 (`lem:divcurl:spacetime`). The smooth current is
constructed by raising the two slots of the second form, contracting
against the first and last slots of its covariant derivative and raising
the remaining slot. No choice of frame enters the resulting vector field.
-/

open Filter Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl

open Tensor

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)

set_option maxRecDepth 8192 in
theorem regular_current {g : BilinearField I M} (hg : SmoothMetric I g)
    {K : Field E M 0 2} {D : Field E M 0 3} {U : Set M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}
    (hK : RegularOn b ∞ K U) (hD : RegularOn b ∞ D U) :
    RegularOn b ∞ (fun p ↦ pointCurrent (hg.flat p) (K p) (D p)) U := by
  let k₁ : Field E M 1 1 := (hg.lowerSlot 0 0).symm K
  let k₂ : Field E M 2 0 := (hg.lowerSlot 1 0).symm k₁
  let P : Field E M 2 3 := fun x ↦ product (r := 2) (s := 0) (r' := 0) (s' := 3) (k₂ x) (D x)
  let A : Field E M 1 2 := fun x ↦ contract 0 0 (P x)
  let B : Field E M 0 1 := fun x ↦ contract 0 1 (A x)
  have h₁ : RegularOn b ∞ k₁ U := hg.smooth_raiseSlot b 0 0 hK
  have h₂ : RegularOn b ∞ k₂ U := hg.smooth_raiseSlot b 1 0 h₁
  have hP : RegularOn b ∞ P U := h₂.product hD
  have hA : RegularOn b ∞ A U := hP.contract 0 0
  have hB : RegularOn b ∞ B U := hA.contract 0 1
  have he : (fun p ↦ pointCurrent (hg.flat p) (K p) (D p)) =
      (hg.lowerSlot (0 : Fin 1) 0).symm B := by funext p; rfl
  rw [he]
  exact hg.smooth_raiseSlot b 0 0 hB

/-- Components of a vector tensor in a single frame, without applying a
smoothness assumption to that frame. -/
theorem vector_component {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis Spatial ℝ V) (w : Tensor V 1 0) (i : Spatial) :
    b.repr (vectorEquiv _ w) i = components b 1 0 w (![i], Fin.elim0) := by
  have h := vector_components b (vectorEquiv _ w) ![i] Fin.elim0
  rw [LinearEquiv.symm_apply_apply, Basis.dualBasis_apply] at h
  exact h.symm

namespace MaximalVacuum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

def currentTensor : Field E M 1 0 :=
  fun p ↦ pointCurrent (h.spatial.flat p) (h.kTensor p) (h.dkTensor p)

def currentVector : TangentField E M := vectorFieldEquiv E M h.currentTensor

theorem currentTensor_regular (hk : RegularOn (finBasis ℝ E) ∞ h.kTensor univ) :
    RegularOn (finBasis ℝ E) ∞ h.currentTensor univ :=
  regular_current h.spatial.toSmoothMetric hk
    (smooth_covariantDerivative h.spatial.toSmoothMetric isOpen_univ hk)

theorem currentVector_smooth (hk : RegularOn (finBasis ℝ E) ∞ h.kTensor univ) :
    SmoothOn h.currentVector univ :=
  (regularOn_vectorFieldEquiv_iff (finBasis ℝ E) (k := ∞) (by simp) isOpen_univ
    h.currentTensor).mpr (h.currentTensor_regular hk)

theorem currentVector_apply (b : Frame h.spatial p) (i : Spatial) :
    inducedField I J j g p (h.currentVector p) (b.val i) =
      current (h.kBlock b) (h.dkArray b) i := by
  refine (b.property.coord (h.currentVector p) i).trans ?_
  exact (vector_component b.val (h.currentTensor p) i).trans
    (pointCurrent_components (h.spatial.flat p) (h.spatial.symm p) b.val
      (fun a l ↦ b.property a l) (h.kTensor p) (h.dkTensor p) i)

theorem currentVector_length (b : Frame h.spatial p) :
    Real.sqrt (inducedField I J j g p (h.currentVector p) (h.currentVector p)) ≤
      h.kLength p * h.dkLength p :=
  h.current_length_bound b _ (h.currentVector_apply b)

theorem covAt_kBlock (b : Frame h.spatial p) (i k l : Spatial) :
    tensorBlock b.val
      (covAt (finBasis ℝ E) h.spatial.toSmoothMetric h.kTensor p (b.val i)) k l =
      h.dkArray b i k l := by
  rw [← covariantDerivative_insert]
  exact insert_basis b.val (h.dkTensor p) i Fin.elim0 ![k,l]

theorem covAt_dkArray (b : Frame h.spatial p) (i k l r : Spatial) :
    tensorThree b.val
      (covAt (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p (b.val i)) k l r =
      h.ddkArray b i k l r := by
  rw [← covariantDerivative_insert, h.ddkArray_components]
  exact insert_basis b.val
    (covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p)
    i Fin.elim0 ![k,l,r]

end MaximalVacuum
end Curvature.DivCurl
