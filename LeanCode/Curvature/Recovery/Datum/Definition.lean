import Curvature.Recovery.Datum.Product
import Curvature.Recovery.Datum.Quantities
import Curvature.Recovery.Order.Scalar

/-!
# The reference forcing datum and its budgets

Definition `st:fd178-1:datum`. The datum lives on a framed product over `[0,S]`, a smooth maximal
vacuum Coulomb slab in normal product coordinates, with a cut `I = [t₋,t₊]` of positive length, a
potential `B` with `-ΔB = curl A`, two fixed phases with one comparison number `K`, the faces of
all signs, angles and levels, and signed data for the entries of `d^j B`. All quantities are
extended norms. A missing family of signed data has the budget `P_j = +∞`, so finiteness of `P_m`
is the existence of the data.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (second)

/-- The parameters `Λ`, `K`, `L`, `L_sp` and `(L_j)` of a datum. A datum of order `m` uses only the
values `L_j` with `1 ≤ j < m`. The bounds `1 ≤ Λ` and `1 ≤ K` belong to the product and to the
phases. -/
structure ForcingConstants where
  /-- `Λ` -/
  metric : ℝ
  /-- `K` -/
  phase : ℝ
  /-- `L` -/
  low : ℝ
  /-- `L_sp` -/
  spatial : ℝ
  /-- `L_j` -/
  step : ℕ → ℝ
  one_le_low : 1 ≤ low
  one_le_spatial : 1 ≤ spatial
  one_le_step : ∀ j, 1 ≤ step j

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {b : BilinearField 𝓘(ℝ,X) N}

/-- Item (i) on one leaf, with the constant `L`. -/
structure ForcingInputs (hb : IsRiemannian 𝓘(ℝ,X) b) (F : LeafInverse.Frame b) (L : ℝ) :
    Prop where
  embedding : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u →
    MemLp u 2 (volumeMeasure hb) ∨ MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
    eLpNorm u 6 (volumeMeasure hb) ≤ ENNReal.ofReal L * slope hb 2 u
  bounded : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 6 (volumeMeasure hb) →
    eLpNorm u ⊤ (volumeMeasure hb) ≤
      ENNReal.ofReal L * (eLpNorm u 6 (volumeMeasure hb) + slope hb 6 u)
  second : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
    MemLp (laplacian hb u) 2 (volumeMeasure hb) →
    eLpNorm (second F u) 2 (volumeMeasure hb) ≤
      ENNReal.ofReal L * eLpNorm (laplacian hb u) 2 (volumeMeasure hb)

variable {hb : IsRiemannian 𝓘(ℝ,X) b} {F : LeafInverse.Frame b} {L L' CS CH : ℝ}

theorem ForcingInputs.mono (h : ForcingInputs hb F L) (hL : L ≤ L') : ForcingInputs hb F L' where
  embedding u hu h₁ h₂ := (h.embedding u hu h₁ h₂).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hL) _)
  bounded u hu h₁ h₂ := (h.bounded u hu h₁ h₂).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hL) _)
  second u hu h₁ h₂ h₃ := (h.second u hu h₁ h₂ h₃).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hL) _)

/-- The scalar inequalities of `st:fm177-1:cap-setting` contain item (i). -/
theorem CapInequalities.forcing (h : CapInequalities hb F CS CH) (hS : CS ≤ L) (hH : CH ≤ L) :
    ForcingInputs hb F L where
  embedding u hu h₁ h₂ := (h.embedding u hu (h₁.elim (fun h => ⟨2,by norm_num,by simp,h⟩)
    fun h => ⟨6,by norm_num,by simp,h⟩) h₂).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hS) _)
  bounded u hu h₁ h₂ := (h.bounded u hu h₁ h₂).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hS) _)
  second u hu h₁ h₂ h₃ := (h.second u hu h₁ h₂ h₃).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hH) _)

end Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M]

/-- The signed data for the entries of `d^j B`, for every order `j`. -/
abbrev EntryData {a b Λ : ℝ} (P : FramedProduct C a b Λ) (K : ClosedCut P.J)
    (B : Cartan.Potential I M) (Φ : FaceFamily I g t) : Type _ := ∀ j : ℕ,
  Option (P.slab.Witnesses P.long K Φ.toSignedPhases (jet C j (matrices B.B)))

/-- Definition `st:fd178-1:datum`, a reference forcing datum of the order `m` with the
parameters `κ` and the size `η`. -/
structure ForcingDatum {κ : ForcingConstants} {S : ℝ} (P : FramedProduct C 0 S κ.metric)
    (K : ClosedCut P.J) (B : Cartan.Potential I M) (Φ : FaceFamily I g t)
    (W : EntryData P K B Φ) (m : ℕ) (η : ℝ) : Prop where
  order : 1 ≤ m
  positive : 0 < η
  small : η ≤ 1
  /-- `t₋ < t₊` -/
  long : K.left < K.right
  /-- `-ΔB = curl A` with `B(t) ∈ L⁶` and `dB(t) ∈ L²` -/
  potential : P.slab.Normalized B
  /-- the two phases of `st:fm145-1:fixed-phase`, with the common comparison number `K` -/
  phases : P.FixedPhases Φ.u κ.phase
  /-- the faces of all signs, angles and levels -/
  faces : Φ.labels = univ
  finite : P.slab.sizeD K η m < ⊤ ∧ P.slab.sizeN K B m < ⊤ ∧ P.slab.sizeE P.long Φ K B m < ⊤ ∧
    P.slab.sizeV₀ K m < ⊤ ∧ FramedSlab.sizeP (W m) < ⊤
  /-- (i) -/
  inputs : ∀ s : K.interval, ForcingInputs
    (C.spatial (P.slab.level (K.interval.inclusion K.subset s)))
    (spatialFrame C (P.slab.level (K.interval.inclusion K.subset s))) κ.low
  /-- (ii), the energies and budgets of order zero -/
  low : P.slab.sizeD K η 0 + P.slab.sizeN K B 0 + P.slab.sizeE P.long Φ K B 0 +
    FramedSlab.sizeP (W 0) ≤ ENNReal.ofReal (κ.low * η)
  /-- (ii), the second line -/
  coefficients : (P.slab.over K).mixedMeet (spatialField C) ⊤ [2,6] +
    (P.slab.over K).mixed ⊤ 6 (temporalField C) +
    (P.slab.over K).mixedMeet (grad C (temporalField C)) ⊤ [2,3] +
    (P.slab.over K).mixedMeet (grad C (matrices B.B)) ⊤ [2,6] +
    (P.slab.over K).mixed ⊤ 6 (time C (matrices B.B)) ≤ ENNReal.ofReal (κ.low * η)
  /-- (ii), the third line -/
  acceleration : P.slab.essTotal K P.long (accelerationField C) +
    (P.slab.over K).mixed ⊤ 2 (accelerationField C) +
    (P.slab.over K).mixed ⊤ 3 (time C (accelerationField C)) +
    (P.slab.over K).mixed 2 ⊤ (temporalField C) +
    (P.slab.over K).mixed 2 (42/13) (time C (temporalField C)) ≤ ENNReal.ofReal (κ.low * η)
  /-- (ii), the fourth line -/
  remainder : P.slab.sizeR K B 0 + P.slab.sizeK K B + P.slab.sizeG K B 0 +
    (P.slab.over K).mixed 2 6 (waveField C (matrices B.B)) ≤ ENNReal.ofReal (κ.low * η ^ 2)
  /-- (iii), the first bound -/
  lower : ∀ j, 1 ≤ j → j < m →
    P.slab.sizeN K B j + P.slab.sizeE P.long Φ K B j + FramedSlab.sizeP (W j) ≤
      ENNReal.ofReal (κ.step j) * P.slab.sizeD K η j
  /-- (iii), the second bound -/
  lower_forcing : ∀ j, 1 ≤ j → j < m → P.slab.sizeV₀ K j + P.slab.sizeG K B j ≤
    ENNReal.ofReal (κ.step j * η) * P.slab.sizeD K η j
  /-- (iv) -/
  spatial : ∀ j, 1 ≤ j → j ≤ m → P.slab.sizeR K B j +
    (P.slab.over K).mixedMeet (jet C (j + 1) (temporalField C)) ⊤ [2,3] ≤
      ENNReal.ofReal (κ.spatial * η) * (P.slab.sizeN K B j + P.slab.sizeD K η j)

namespace FramedProduct

variable {a b Λ : ℝ} (P : FramedProduct C a b Λ) (K : ClosedCut P.J) (B : Cartan.Potential I M)
  (Φ : FaceFamily I g t) (W : EntryData P K B Φ) (η : ℝ)

/-! ### The budgets -/

/-- `H_j = N_j + D_j` -/
def budgetH (j : ℕ) : ℝ≥0∞ := P.slab.sizeN K B j + P.slab.sizeD K η j

/-- `Z_j = 𝓔_j + H_j` -/
def budgetZ (j : ℕ) : ℝ≥0∞ := P.slab.sizeE P.long Φ K B j + P.budgetH K B η j

/-- `X_0 = H_0` and `X_j = H_j + V_j` for `j ≥ 1` -/
def budgetX : ℕ → ℝ≥0∞
  | 0 => P.budgetH K B η 0
  | j + 1 => P.budgetH K B η (j + 1) + P.slab.sizeV₀ K (j + 1)

/-- `Y_m = X_m + Z_m + P_m` -/
def budgetY (m : ℕ) : ℝ≥0∞ :=
  P.budgetX K B η m + P.budgetZ K B Φ η m + FramedSlab.sizeP (W m)

end FramedProduct

namespace ForcingDatum

variable {κ : ForcingConstants} {S : ℝ} {P : FramedProduct C 0 S κ.metric} {K : ClosedCut P.J}
  {B : Cartan.Potential I M} {Φ : FaceFamily I g t} {W : EntryData P K B Φ} {m : ℕ} {η : ℝ}
  (D : ForcingDatum P K B Φ W m η)
include D

/-- All the quantities of the orders at most `m` are finite. -/
theorem finite_all {j : ℕ} (hj : j ≤ m) : P.slab.sizeD K η j < ⊤ ∧ P.slab.sizeN K B j < ⊤ ∧
    P.slab.sizeE P.long Φ K B j < ⊤ ∧ FramedSlab.sizeP (W j) < ⊤ ∧
    (1 ≤ j → P.slab.sizeV₀ K j < ⊤) := by
  have hD : P.slab.sizeD K η j < ⊤ := (P.slab.sizeD_mono η hj).trans_lt D.finite.1
  have hN : P.slab.sizeN K B j < ⊤ := (P.slab.sizeN_mono hj).trans_lt D.finite.2.1
  rcases hj.eq_or_lt with rfl | hm
  · exact ⟨hD,hN,D.finite.2.2.1,D.finite.2.2.2.2,fun _ => D.finite.2.2.2.1⟩
  rcases Nat.eq_zero_or_pos j with rfl | h₁
  · have h := D.low.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hD,hN,(le_add_left le_rfl).trans_lt ((le_add_right le_rfl).trans_lt h),
      (le_add_left le_rfl).trans_lt h,fun h => absurd h (by norm_num)⟩
  · have h := (D.lower j h₁ hm).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
    exact ⟨hD,hN,(le_add_left le_rfl).trans_lt ((le_add_right le_rfl).trans_lt h),
      (le_add_left le_rfl).trans_lt h,fun _ => (le_add_right le_rfl).trans_lt
        ((D.lower_forcing j h₁ hm).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD))⟩

/-- The signed data exist for all the orders at most `m`. -/
theorem exists_data {j : ℕ} (hj : j ≤ m) : ∃ w, W j = some w := by
  have h := (D.finite_all hj).2.2.2.1
  rcases hw : W j with _ | w
  · rw [hw] at h
    exact absurd h (lt_irrefl _)
  · exact ⟨w,rfl⟩

/-- The budgets are finite, so they are real numbers. -/
theorem budget_lt_top {j : ℕ} (hj : j ≤ m) : P.budgetH K B η j < ⊤ ∧
    P.budgetZ K B Φ η j < ⊤ ∧ P.budgetX K B η j < ⊤ ∧ P.budgetY K B Φ W η m < ⊤ := by
  have hH {i : ℕ} (hi : i ≤ m) : P.budgetH K B η i < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨(D.finite_all hi).2.1,(D.finite_all hi).1⟩
  have hZ {i : ℕ} (hi : i ≤ m) : P.budgetZ K B Φ η i < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨(D.finite_all hi).2.2.1,hH hi⟩
  have hX {i : ℕ} (hi : i ≤ m) : P.budgetX K B η i < ⊤ := by
    cases i with
    | zero => exact hH hi
    | succ i =>
      exact ENNReal.add_lt_top.mpr ⟨hH hi,(D.finite_all hi).2.2.2.2 (Nat.succ_pos i)⟩
  exact ⟨hH hj,hZ hj,hX hj,ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hX le_rfl,hZ le_rfl⟩,(D.finite_all le_rfl).2.2.2.1⟩⟩

/-- Only the parameters `L_j` with `1 ≤ j < m` enter a datum of the order `m`. -/
theorem congr_step {q : ℕ → ℝ} (hq : ∀ j, 1 ≤ q j) (he : ∀ j, 1 ≤ j → j < m → q j = κ.step j) :
    ForcingDatum (κ := { κ with step := q, one_le_step := hq }) P K B Φ W m η :=
  { D with
    lower := fun j h₁ h₂ => by
      change _ ≤ ENNReal.ofReal (q j) * _
      rw [he j h₁ h₂]
      exact D.lower j h₁ h₂
    lower_forcing := fun j h₁ h₂ => by
      change _ ≤ ENNReal.ofReal (q j * η) * _
      rw [he j h₁ h₂]
      exact D.lower_forcing j h₁ h₂ }

end ForcingDatum

end Curvature.Recovery
