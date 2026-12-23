import Curvature.Coulomb.TimeRecord.Window.Prefix
import Curvature.LowReference.Export.Result
import Curvature.LowReference.ExportTransfer.Leaves
import Curvature.LowReference.LowEstimates
import Curvature.Recovery.AtomData.EntryProduct
import Curvature.Registration.SignedReference.Controls

/-!
# The Cartan bounds of an export

The statement of `st:fd180-7:cartan`. The normalized member of a selected product of length one is a
framed product over `[0,1]` which has the lapse, the metric, the frame and the potential of the
selected product in the original labels. If it satisfies the low estimates of `st:fd179-1:low` with
the size `m` and the constant `U₀`, then for `m ≤ η ≤ 1` and both signs the export satisfies the
bounds `UnitSlab.CartanBounds` at the size `η`, with a constant which depends only on `U₀`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

/-! ### The bounds on a unit slab -/

namespace Curvature.Registration.UnitSlab

open Harmonic (X)

variable {terminal : Bool} (R : UnitSlab terminal)

/-- The unit slab contains the points of the cap at time zero. -/
theorem carrier_nonempty : Nonempty R.M := ⟨R.cap 0⟩

/-- The weak norm `‖Z(τ)‖_{3,∞}` on the leaf at the time `τ`. -/
def weakRemainder (s : R.J) : ℝ≥0∞ :=
  Cartan.Mixed.Size.weakThree.eval (R.μ s) fun x => (R.arrayLength R.Z (R.j s x)).toNNReal

/-- The conclusions of `st:fd180-7:cartan` for the slab R at the size `η` with the constant C. The
Ricci term of the slice budget belongs to the geometry of the leaf and is not estimated here. -/
structure CartanBounds (C η : ℝ) : Prop where
  /-- (LB1) with all entries of the arrays -/
  leaf : haveI := R.carrier_nonempty; R.cartan.framed.LeafBounds R.potential C η
  /-- the equation on compact tests, with `B ∈ L⁶` and `dB ∈ L²` on every leaf -/
  normalized : haveI := R.carrier_nonempty; R.cartan.framed.Normalized R.potential
  /-- the equation at every point, including the caps -/
  potential : R.potentialEquation
  energy : R.inEnergy
  sobolev : R.sobolev C
  /-- the displayed estimate with the suprema over all times -/
  temporal : (⨆ s : R.J, (R.arraySize (R.d R.A₀) s 2 + R.weakRemainder s)) +
      R.arrayMixed R.A₀ 2 (.lp ⊤) + R.arrayMixed (R.dt R.A₀) 2 (.lp (42/13)) ≤
    ENNReal.ofReal (C * η^2)
  /-- `‖A - curl B‖_{L²L^∞}` -/
  remainder : R.remainder ≤ ENNReal.ofReal (C * η^2)
  derivative : R.errorDerivative ≤ ENNReal.ofReal (C * η^2)
  mixed : R.mixedBudget ≤ ENNReal.ofReal (C * η^2)
  slice : ∀ s : R.J, R.sliceBudget s ≤ ENNReal.ofReal (C * η) + R.ricciSize s
  coulomb : R.C.Coulomb
  measurable : Measurable R.weakRemainder

end Curvature.Registration.UnitSlab

/-! ### The normalized member -/

namespace Curvature.LowReference.ExportTransfer

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Connection (Setting)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Export (domain_iff frameSign sign_cancel)
open LowReference.Selected
open Optical.Lapse (slab)
open Recovery (FaceFamily FramedProduct)
open Registration.UnitTime (domain sign)
open Terminal (InputChoices PreparedInput)

universe u

/-- The time `qτ` of the forward member as a function of the time `τ` of the export. -/
def clockTime (b : Bool) : domain b ≃ᵐ Icc (0:ℝ) 1 where
  toFun τ := ⟨sign b * τ.val,(domain_iff b τ.val).mp τ.property⟩
  invFun s := ⟨sign b * s.val,(domain_iff b _).mpr (by rw [sign_cancel]; exact s.property)⟩
  left_inv τ := Subtype.ext (sign_cancel b τ.val)
  right_inv s := Subtype.ext (sign_cancel b s.val)
  measurable_toFun := (measurable_subtype_coe.const_mul (sign b)).subtype_mk
  measurable_invFun := (measurable_subtype_coe.const_mul (sign b)).subtype_mk

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D : PreparedInput Q} (R : SelectedProduct.{u} N D 1)
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Setting I₀ g₀ t₀}

/-- The point `X(qτ,x)` of the export with the time `τ` and the original label x. -/
def signedLeaf (b : Bool) (τ : domain b) (x : X) : R.M := R.F (sign b * τ.val,x)

/-- The framed product P with the potential `B₀` is the normalized member of the selected product R:
in the original labels it has the lapse, the metric, the frame and the mixed potential of R. -/
structure Member (P : FramedProduct C₀ 0 1 2) (B₀ : Potential I₀ M₀) : Prop where
  product : Coulomb.TimeRecord.Prefix R.product (Recovery.AtomData.labels P)
  potential : ∀ z ∈ slab 1, ∀ l, B₀.B l (P.point z) = R.forwardPotential.B l (R.F z)

end Curvature.LowReference.ExportTransfer

/-- The statement of `st:fd180-7:cartan` for the constants `U₀` and `Cca`, for all selected products
of length one, both signs and all normalized members. -/
def Curvature.LowReference.ExportTransfer.CartanTransfer.{u,v₁,v₂,v₃} (U₀ Cca : ℝ) : Prop :=
  ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {Q : Terminal.InputChoices p}
    {N : LowReference.Selected.BufferNumbers} {D : Terminal.PreparedInput Q}
    (R : LowReference.Selected.SelectedProduct.{u} N D 1) (b : Bool)
    {E₀ : Type v₁} {H₀ : Type v₂} {M₀ : Type v₃} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
    {C₀ : Connection.Setting I₀ g₀ t₀} (P : Recovery.FramedProduct C₀ 0 1 2)
    (B₀ : Cartan.Potential I₀ M₀) (Φ₀ : Recovery.FaceFamily I₀ g₀ t₀) {m η : ℝ},
    ExportTransfer.Member R P B₀ → LowEstimates P B₀ Φ₀ U₀ m → m ≤ η → η ≤ 1 →
      (R.exported b).CartanBounds Cca η
