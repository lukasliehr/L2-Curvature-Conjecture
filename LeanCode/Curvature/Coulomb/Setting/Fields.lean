import Curvature.Hilbert.ManifoldEnergy.Measure
import Curvature.Sequence.Bundle
import Curvature.Sequence.Bundle.Norm
import Curvature.Weighted.Basic
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Fields with values in a fixed space and their weak covariant derivatives

For `st:coulomb-restart:setting`. A field of rank `i` is a covariant tensor with values in
the fixed real inner-product space `V`. Rank zero gives functions, rank one the external
one-forms. The entries are taken in the coordinate frame of any chart of the maximal
atlas. The weak covariant derivative is given by the slot formula on these entries, with
the weak partials for Lebesgue measure on the chart target. The new slot comes first.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)
open Atlas (coefficients constantField)

local notation "I" => 𝓘(ℝ, X)

abbrev axes : Basis (Fin 3) ℝ X := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- Covariant tensors of rank `i` with values in `V`. -/
abbrev Field (M V : Type*) [TopologicalSpace M] [ChartedSpace X M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (i : ℕ) :=
  Sequence.Bundle.Field X (Bundle.Trivial M V) i

section Entries

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {i : ℕ}

/-- Functions are the fields of rank zero. -/
abbrev function (v : M → V) : Field M V 0 := Sequence.Bundle.scalar X (V := Bundle.Trivial M V) v

/-- The components in the coordinate frame, read on the chart target. -/
def entry (χ : OpenPartialHomeomorph M X) (U : Field M V i) (J : Fin i → Fin 3) (y : X) : V :=
  U (χ.symm y) fun j => constantField χ (axes (J j)) (χ.symm y)

@[simp] theorem entry_function (χ : OpenPartialHomeomorph M X) (v : M → V) (J : Fin 0 → Fin 3) :
    entry χ (function v) J = v ∘ χ.symm := rfl

/-- The connection terms on the slots in the direction of the coordinate vector `a`. -/
def slots (g : BilinearField I M) (χ : OpenPartialHomeomorph M X) (U : Field M V i) (a : Fin 3)
    (J : Fin i → Fin 3) (y : X) : V :=
  ∑ j, ∑ k, axes.dualBasis k (Chart.christoffel (coefficients χ g) y (axes a) (axes (J j))) •
    entry χ U (update J j k) y

/-- `W` is a weak covariant derivative of `U`. -/
def WeakCov (g : BilinearField I M) (U : Field M V i) (W : Field M V (i + 1)) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M, ∀ (a : Fin 3) (J : Fin i → Fin 3),
    HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis a] (entry χ U J)
      (fun y => entry χ W (Fin.cons a J) y + slots g χ U a J y)

/-- Local Sobolev regularity of all components in all charts. -/
def LocalSobolev (m : ℕ) (U : Field M V i) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M, ∀ J, Weighted.LocalSobolev ⟨χ.target,χ.open_target⟩ m (entry χ U J)

/-- Functions have no connection terms. -/
theorem weakCov_function {g : BilinearField I M} {v : M → V} {w : Field M V 1} :
    WeakCov g (function v) w ↔ ∀ χ ∈ maximalAtlas I ∞ M, ∀ a : Fin 3,
      HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis a] (v ∘ χ.symm)
        (entry χ w fun _ => a) := by
  have he (χ : OpenPartialHomeomorph M X) (a : Fin 3) (J : Fin 0 → Fin 3) :
      (fun y => entry χ w (Fin.cons a J) y + slots g χ (function v) a J y) =
        entry χ w fun _ => a := by
    funext y
    rw [slots,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact congrArg (entry χ w · y) (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
  refine ⟨fun h χ hχ a => ?_,fun h χ hχ a J => ?_⟩
  · have hh := h χ hχ a Fin.elim0
    rwa [he] at hh
  · rw [he]
    exact h χ hχ a

/-- The coordinate vectors are the images of the axes under the inverse chart. -/
theorem constantField_symm {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) {y : X}
    (hy : y ∈ χ.target) (u : X) :
    constantField χ u (χ.symm y) = mfderiv I I χ.symm y u := by
  have h := DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv
    (Atlas.differential hχ (χ.map_target hy))) u
  refine h.trans ?_
  change mfderiv I I χ.symm (χ (χ.symm y)) u = _
  rw [χ.right_inv hy]

/-- The coordinate frame determines a field at each point of the chart. -/
theorem entry_ext {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)
    {U W : Field M V i} {y : X} (hy : y ∈ χ.target) (h : ∀ J, entry χ U J y = entry χ W J y) :
    U (χ.symm y) = W (χ.symm y) := by
  let e := Atlas.differential hχ (χ.map_target hy)
  let b : Basis (Fin 3) ℝ (TangentSpace I (χ.symm y)) := axes.map e.symm.toLinearEquiv
  have hb (k : Fin 3) : b k = constantField χ (axes k) (χ.symm y) := by
    rw [Basis.map_apply]
    exact (DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv e) (axes k)).symm
  refine Basis.ext_multilinear (fun _ => b) fun J => ?_
  simp only [hb]
  exact h J

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

/-- The weak covariant derivative is unique up to null sets of the Riemannian volume. -/
theorem WeakCov.unique [CompleteSpace V] {U : Field M V i} {W W' : Field M V (i + 1)}
    (h : WeakCov g U W) (h' : WeakCov g U W') : ∀ᵐ x ∂volumeMeasure hg, W x = W' x := by
  apply Hilbert.ManifoldEnergy.ae_of_charts hg
  intro χ hχ
  have he (J : Fin (i + 1) → Fin 3) := (h χ hχ (J 0) (Fin.tail J)).unique (h' χ hχ (J 0) (Fin.tail J))
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet,ae_all_iff.mpr he] with y hy hy'
  refine entry_ext hχ hy fun J => ?_
  have hh := add_right_cancel (hy' J)
  rwa [Fin.cons_self_tail] at hh

/-- Only the classes of the two fields matter. -/
theorem WeakCov.congr {U U' : Field M V i} {W W' : Field M V (i + 1)} (h : WeakCov g U W)
    (hU : ∀ᵐ x ∂volumeMeasure hg, U x = U' x) (hW : ∀ᵐ x ∂volumeMeasure hg, W x = W' x) :
    WeakCov g U' W' := by
  intro χ hχ a J
  have h₁ := Hilbert.ManifoldEnergy.ae_chart hg hχ hU
  have h₂ := Hilbert.ManifoldEnergy.ae_chart hg hχ hW
  refine (h χ hχ a J).congr ?_ ?_
  · filter_upwards [h₁] with y hy
    rw [entry,entry,hy]
  · filter_upwards [h₁,h₂] with y hy hy'
    simp only [slots,entry,hy,hy']

end Entries

end Curvature.Coulomb
