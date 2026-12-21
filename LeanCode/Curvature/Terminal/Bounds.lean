import Curvature.Terminal.Bounds.Production
import Curvature.Terminal.Bounds.Orders

/-!
# Terminal estimates on the given signed input

Definition `terminal:bounds`. Each constant depends on the order
and is chosen uniformly over the entire input domain. For each
eligible pair the terminal fields and labels are those supplied by
the one normalized input. All orders use its same two phases.
-/

open Filter MeasureTheory Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal

open Registration (NormalizedInput)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η : ℝ}

/-- The slice and ambient universes can be chosen independently.
In particular a physical leaf and its spacetime can have the same
universe, and neither is tied to the spectral label space. -/
structure Bounds.{u,v,m,n,f,l} (A : NormalizedInput.{u,v} s cStar Cext M η) where
  b : ℕ → ℝ
  L : ℕ → ℝ
  C : ℕ → ℝ
  one_b : ∀ p, 1 ≤ b p
  one_L : ∀ p, 1 ≤ L p
  one_C : ∀ p, 1 ≤ C p
  finite : ∀ z : Domain s cStar η, ∀ j, majorant A z j < ⊤
  cap : CapBounds.{u,v,m,n,f,l} A b L
  spectra : ∀ z : Domain s cStar η, Spectra (terminal A z)
  primary : ∀ z : Domain s cStar η, ∀ p,
    Orders.primary (terminal A z).R p + (spectra z).cost p ≤
      ENNReal.ofReal (C p) * majorant A z p
  secondary : ∀ z : Domain s cStar η, ∀ p, 1 ≤ p →
    Orders.secondary (terminal A z).R p ≤ ENNReal.ofReal (C p) * majorant A z p

namespace Bounds

variable {A : NormalizedInput s cStar Cext M η} (B : Bounds A) (z : Domain s cStar η)

theorem atom_cost (p : ℕ) :
    (B.spectra z).cost p ≤ ENNReal.ofReal (B.C p) * majorant A z p :=
  le_add_self.trans (B.primary z p)

include B in
theorem finite_majorants : Monotone (majorant A z) ∧ ∀ j,
    ENNReal.ofReal η ≤ majorant A z j ∧ majorant A z j < ⊤ :=
  ⟨majorant_mono A z,fun j => ⟨majorant_lower A z j,B.finite z j⟩⟩

end Bounds
end Curvature.Terminal
