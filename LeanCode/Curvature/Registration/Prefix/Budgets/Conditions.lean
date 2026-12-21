import Curvature.Registration.Prefix.Budgets.Cylinder
import Curvature.Registration.ReferenceSlab

/-!
# Optional hypotheses on a single curvature window

Items (4)–(6) of `jet:setting` are separate from the geometry.
The majorant sequence is fixed across orders and only its prefix
is tested. Atom data involve the listed distinct indices. Repeated
occurrences of one scalar field use a single representation.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Jets

open Extension.Classical (Choices Setup)
open Curvature.Terminal
universe u v w z a b r

structure Majorants (j : ℕ) (D : ℕ → ℝ) (ε L : ℝ) : Prop where
  positive : 0 < L
  zero : D 0 = ε
  lower : ∀ q ≤ j, ε ≤ D q
  monotone : MonotoneOn D (Iic j)
  product : ∀ k : ℕ, 1 ≤ k → ∀ p : Fin k → ℕ, (∑ i, p i) ≤ j →
    (∏ i, D (p i)) ≤ L * ε^(k-1) * D (∑ i, p i)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Family.Base W F A)

structure Coefficients (j : ℕ) (D : ℕ → ℝ) (C₀ C : ℝ) : Prop where
  low_pos : 0 < C₀
  pos : 0 < C
  Z : I.cylinderWeak I.cap.R.Z ≤ ENNReal.ofReal (C₀ * (F.C' * η))
  error : ∀ s : ℕ, 1 ≤ s → s < j → ∀ l : Word s, ∀ β : Slot,
    I.cylinderSize (errorDerivative I.cap.R l β) 3 ≤ ENNReal.ofReal (C * D s)
  A : ∀ s : ℕ, 1 ≤ s → s < j → ∀ p ≤ s,
    I.cylinderSize (Orders.ordered I.cap.R p I.cap.R.C.A) 6 ≤ ENNReal.ofReal (C * D p)
  high : ∀ s : ℕ, 1 ≤ s → s < j → ∀ p ≤ s,
    I.cylinderSize (Orders.ordered I.cap.R p (I.cap.R.dt I.cap.R.C.spatialA)) 6 +
      I.cylinderSize (Orders.ordered I.cap.R p I.cap.R.C.A) ⊤ ≤
        ENNReal.ofReal (C * D (p+1))

abbrev AtomIndex :=
  {i : Spatial × Spatial × Slot × Slot // i.1 ≠ i.2.1 ∧ i.2.2.1 ≠ i.2.2.2}

def atomEntry {p : ℕ} (l : Word p) (h : AtomIndex) :=
  Connection.D (𝓡∂ 4) (I.cap.R.C.e h.val.1.succ)
    (Orders.entry I.cap.R p l h.val.2.1 h.val.2.2.1 h.val.2.2.2)

structure Atoms (j : ℕ) (D : ℕ → ℝ) (C : ℝ) where
  pos : 0 < C
  rep : ∀ p : ℕ, p < j → ∀ l : Word p, ∀ h : AtomIndex,
    UnitRepresentation.{a,r} I.cap.B.phases 2 (atomEntry I l h)
  profile : ∀ p : ℕ, ∀ hp : p < j, ∀ l : Word p, ∀ h : AtomIndex,
    Cartan.Plancherel.Joint (rep p hp l h).coefficient
  cost : ∀ p : ℕ, ∀ hp : p < j, ∀ l : Word p,
    (∑ h, (rep p hp l h).coefficient.budget) ≤ ENNReal.ofReal (C * D (p+1))

namespace Atoms

variable {I} {j : ℕ} {D : ℕ → ℝ} {C : ℝ} (H : Atoms I j D C)
    (p : ℕ) (hp : p < j) (l : Word p) (h : AtomIndex)

theorem identity (K : Set I.cap.R.M) (hk : IsCompact K) (i : Slot) :
    let Q := H.rep p hp l h
    ⇑(Q.family.synthesis (EuclideanSpace.basisFun (Fin 4) ℝ) Q.coefficient
      (H.profile p hp l h) K i) =ᵐ[I.cap.R.dV.restrict K]
      Connection.D (𝓡∂ 4) (I.cap.R.C.e i) (atomEntry I l h) := by
  intro Q
  refine (Q.represents.identity (H.profile p hp l h) K hk i).trans (.of_forall fun x => ?_)
  exact indicator_of_mem (show x ∈ I.cap.R.τ ⁻¹' I.cap.R.J.carrier from I.cap.R.slab.values x) _

theorem cut (γ : (H.rep p hp l h).sources.Γ) :
    (H.rep p hp l h).family.cut γ =
      Icc (-1) ((H.rep p hp l h).sources.birth γ).val :=
  ((H.rep p hp l h).retains.cut_eq _ γ).trans ((H.rep p hp l h).sources.terminal_cut γ)

end Atoms
end Curvature.Registration.Prefix.Jets
