import Curvature.Optical.FixedFace.Ordinary.Families
import Curvature.Recovery.Datum.Facts

/-!
# All reference forcing data with fixed parameters

For Definition `st:fd178-1:datum`. In its estimates `≲_m` stands for a finite constant which depends
only on `m, Λ, K, L, L_sp, (L_j)`. A `ForcingModel κ m` is a datum of the order `m` with the
parameters `κ`, together with all its spaces and fields. A bound `f ≲ g` over this type therefore
has one constant for all data. The entries, faces and times enter as further indices.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)

set_option linter.checkUnivs false in
/-- A reference forcing datum of `st:fd178-1:datum` of the order `m` with the parameters `κ`,
together with its spaces and all its fields. -/
structure ForcingModel (κ : ForcingConstants) (m : ℕ) where
  {E : Type u₁}
  {H : Type u₂}
  {M : Type u₃}
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [topH : TopologicalSpace H]
  [topM : TopologicalSpace M]
  [charted : ChartedSpace H M]
  [measurable : MeasurableSpace M]
  [borel : BorelSpace M]
  {I : ModelWithCorners ℝ E H}
  [manifold : IsManifold I ∞ M]
  {g : BilinearField I M}
  {t : M → ℝ}
  C : Setting I g t
  S : ℝ
  P : FramedProduct C 0 S κ.metric
  K : ClosedCut P.J
  B : Cartan.Potential I M
  Φ : FaceFamily I g t
  W : EntryData P K B Φ
  η : ℝ
  datum : ForcingDatum P K B Φ W m η

attribute [instance] ForcingModel.normed ForcingModel.inner ForcingModel.finite ForcingModel.topH
  ForcingModel.topM ForcingModel.charted ForcingModel.measurable ForcingModel.borel
  ForcingModel.manifold

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ} (x : ForcingModel.{u₁,u₂,u₃} κ m)

instance : SecondCountableTopology x.M := x.P.secondCountable

instance : T2Space x.M := x.P.hausdorff

/-- The slab over `[0,S]`. -/
abbrev h : FramedSlab x.C x.P.J (fun _ => X) x.P.leaf := x.P.slab

/-- The leaves over the cut `I = [t₋,t₊]`. -/
abbrev leaves : Leaves x.K.interval (fun _ => X) x.M := x.P.slab.over x.K

/-! ### The arrays -/

/-- `A` -/
abbrev A : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := spatialField x.C
/-- `A₀` -/
abbrev A₀ : x.M → Unit × Fin 4 × Fin 4 → ℝ := temporalField x.C
/-- `𝐑` -/
abbrev R : x.M → (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ := curvatureField x.C
/-- `a` -/
abbrev a : x.M → Fin 3 → ℝ := accelerationField x.C
/-- `B` -/
abbrev B' : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := matrices x.B.B
/-- `G = □B` -/
abbrev G : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := waveField x.C x.B'

theorem smooth_A : SmoothArray x.I x.A := (fields_smooth x.C).1
theorem smooth_A₀ : SmoothArray x.I x.A₀ := (fields_smooth x.C).2.1
theorem smooth_R : SmoothArray x.I x.R := (fields_smooth x.C).2.2.2.1
theorem smooth_a : SmoothArray x.I x.a := (fields_smooth x.C).2.2.2.2.1
theorem smooth_B' : SmoothArray x.I x.B' := fun a => x.B.smooth a.1 a.2.1 a.2.2
theorem smooth_G : SmoothArray x.I x.G := x.smooth_B'.waveWord []

/-! ### The quantities and budgets -/

/-- `D_j` -/
def D (j : ℕ) : ℝ≥0∞ := x.P.slab.sizeD x.K x.η j
/-- `N_j` -/
def N (j : ℕ) : ℝ≥0∞ := x.P.slab.sizeN x.K x.B j
/-- `𝓔_j` -/
def energy (j : ℕ) : ℝ≥0∞ := x.P.slab.sizeE x.P.long x.Φ x.K x.B j
/-- `V_j`, used for `j ≥ 1` -/
def V (j : ℕ) : ℝ≥0∞ := x.P.slab.sizeV₀ x.K j
/-- `J_j` -/
def forcing (j : ℕ) : ℝ≥0∞ := x.P.slab.sizeJ x.K x.B j
/-- `P_j` -/
def signed (j : ℕ) : ℝ≥0∞ := FramedSlab.sizeP (x.W j)
/-- `H_j` -/
def H' (j : ℕ) : ℝ≥0∞ := x.P.budgetH x.K x.B x.η j
/-- `Z_j` -/
def Z (j : ℕ) : ℝ≥0∞ := x.P.budgetZ x.K x.B x.Φ x.η j
/-- `X_j` -/
def X' (j : ℕ) : ℝ≥0∞ := x.P.budgetX x.K x.B x.η j
/-- `Y_m` -/
def Y : ℝ≥0∞ := x.P.budgetY x.K x.B x.Φ x.W x.η m

theorem eta_le_D (j : ℕ) : ENNReal.ofReal x.η ≤ x.D j := x.P.slab.le_sizeD x.η j

theorem D_mono : Monotone x.D := x.P.slab.sizeD_mono x.η

theorem N_mono : Monotone x.N := x.P.slab.sizeN_mono

theorem quantities_lt_top {j : ℕ} (hj : j ≤ m) : x.D j < ⊤ ∧ x.N j < ⊤ ∧ x.energy j < ⊤ ∧
    x.signed j < ⊤ ∧ (1 ≤ j → x.V j < ⊤) := x.datum.finite_all hj

theorem budgets_lt_top {j : ℕ} (hj : j ≤ m) : x.H' j < ⊤ ∧ x.Z j < ⊤ ∧ x.X' j < ⊤ ∧ x.Y < ⊤ :=
  x.datum.budget_lt_top hj

theorem Y_eq : x.Y = x.X' m + x.Z m + x.signed m := rfl

theorem H_le_X (j : ℕ) : x.H' j ≤ x.X' j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_add_right le_rfl

theorem V_le_X {j : ℕ} (hj : 1 ≤ j) : x.V j ≤ x.X' j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact le_add_left le_rfl

end ForcingModel

end Curvature.Recovery
