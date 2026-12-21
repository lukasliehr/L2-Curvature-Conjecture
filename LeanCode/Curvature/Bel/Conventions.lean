import Curvature.Bel.Conventions.Cone
import Curvature.Bel.Conventions.Blocks
import Curvature.Bel.Conventions.Weyl
import Curvature.DivCurl.Vacuum.Basic
import Curvature.Geometry.CurvatureTensor
import Curvature.Geometry.ObserverTensor
import Curvature.Tensor.Derivative.Field

/-!
# Bel–Robinson conventions on spacetime

Definition 19.1 (`st:bel:conventions`). The smooth fields use the maximal
atlas, the geometric derivative, and the original tangent fibres.
Time orientation and positive determinant orientation are separate.
-/

open Module Set IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

section Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {g : BilinearField I M} {p : M}

def Causal (g : BilinearField I M) {p : M} (X : TangentSpace I p) : Prop :=
  X ≠ 0 ∧ g p X X ≤ 0

theorem causal_iff (X : TangentSpace I p) :
    Causal g X ↔ NullVector g X ∨ Timelike g X := by
  constructor
  · intro h
    exact h.2.eq_or_lt.imp (fun e => ⟨h.1,e⟩) id
  · rintro (⟨hne,h⟩ | h)
    · exact ⟨hne,h.le⟩
    · exact ⟨by rintro rfl; simp [Timelike] at h, le_of_lt h⟩

variable [IsManifold I ∞ M]

def FutureUnit (o : DivCurl.TimeOrientation I g) {p : M} (T : TangentSpace I p) : Prop :=
  o.future p T ∧ g p T T = -1

def FutureCausal (o : DivCurl.TimeOrientation I g) {p : M} (X : TangentSpace I p) : Prop :=
  Causal g X ∧ ∀ T : TangentSpace I p, FutureUnit o T → g p X T < 0

structure TFrame (o : DivCurl.TimeOrientation I g)
    (w : Orientation ℝ (TangentSpace I p) Slot)
    (T : TangentSpace I p) (b : Basis Slot ℝ (TangentSpace I p)) : Prop where
  future : FutureUnit o T
  head : b 0 = T
  frame : Observer.LorentzFrame (g p).toBilinForm b 0
  positive : b.orientation = w

variable [FiniteDimensional ℝ E] {o : DivCurl.TimeOrientation I g}
    {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}

theorem TFrame.observer (h : TFrame o w T b) (hg : IsLorentzian I g)
    {r s : ℕ} (X : Tensor (TangentSpace I p) r s) :
    hg.observerNorm h.future.2 X ^ 2 = ∑ i, (Tensor.components b r s X i) ^ 2 :=
  (hg.observerNorm_sq h.future.2 X).trans
    (hg.observerSquared_ortho h.future.2 h.frame h.head X)

omit [IsManifold I ∞ M] in
theorem lorentz_frame (hg : IsLorentzian I g) (hd : finrank ℝ E = 4) (p : M) :
    ∃ b : Basis Slot ℝ (TangentSpace I p), Observer.LorentzFrame (g p).toBilinForm b 0 := by
  obtain ⟨c,hc⟩ := hg.frame p
  let e := finCongr hd
  refine ⟨c.reindex e, fun i j => ?_⟩
  have he : e ⟨0, by omega⟩ = (0 : Slot) := rfl
  rw [Basis.reindex_apply,Basis.reindex_apply,hc]
  simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq,he]

end Observer

abbrev Model := EuclideanSpace ℝ Slot
abbrev basis : Basis Slot ℝ Model := (EuclideanSpace.basisFun Slot ℝ).toBasis

local notation "I" => 𝓘(ℝ, Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] {g : BilinearField I M} {p : M}

/-- A smooth orientation described by positive coordinate neighbourhoods. -/
structure SpaceOrientation (M : Type*) [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] where
  fibre : ∀ p : M, Orientation ℝ (TangentSpace I p) Slot
  local_positive : ∀ p, ∃ (χ : OpenPartialHomeomorph M Model) (hχ : χ ∈ maximalAtlas I ∞ M),
    p ∈ χ.source ∧ ∀ q (hq : q ∈ χ.source),
      (Atlas.coordinateBasis hχ hq basis).orientation = fibre q

omit [IsManifold I ∞ M] in
theorem coordinates {χ : OpenPartialHomeomorph M Model}
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (i : Slot) :
    Atlas.coordinateBasis hχ hp basis i = (Atlas.differential hχ hp).symm (basis i) ∧
    (Atlas.coordinateBasis hχ hp basis).dualBasis i =
      (basis.dualBasis i).comp (Atlas.differential hχ hp).toLinearEquiv.toLinearMap :=
  ⟨Atlas.coordinateBasis_apply _ _ _ _, Tensor.dual_coordinateBasis _ _ _ _⟩

theorem derivative (hg : IsLorentzian I g) {s : ℕ} (F : Tensor.Field Model M 0 s)
    (v : TangentSpace I p) :
    Tensor.insert 0 v (Tensor.covariantDerivative basis hg.toSmoothMetric F p) =
      Tensor.covAt basis hg.toSmoothMetric F p v :=
  Tensor.covariantDerivative_insert _ _ _ _ _

/-- Smoothness is tested only on the specified open set. -/
structure IsWeylFieldOn (hg : IsLorentzian I g) (F : Tensor.Field Model M 0 4)
    (U : Set M) : Prop where
  isOpen : IsOpen U
  smooth : Tensor.RegularOn basis ∞ F U
  weyl : ∀ p ∈ U, letI := tangent_finite I p
    IsWeyl (hg.flat p) (F p)

end Curvature.Bel
