import Curvature.Initial.ScalarPackets.Basic

/-!
# The scalar assembly tests

Definition `st:scalar-assembly:packet-def` (P1)–(P6) and (P8).
Each pairing test includes membership in spatial L² for its entries.
The angular and radial tests are independent.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

def K₁ (Λ d : ℝ) : ℝ :=
  Λ⁻¹ * (d ^ 2)⁻¹ * (√(Λ^(-(1/2:ℝ)) / d) + d)

def Partitions.opposites (P : Partitions) : Finset (Fin P.N × Fin P.N) := by
  classical
  exact Finset.univ.filter fun z => P.opposite z.1 z.2

@[simp] theorem Partitions.mem_opposites (P : Partitions) (z : Fin P.N × Fin P.N) :
    z ∈ P.opposites ↔ P.opposite z.1 z.2 := by
  classical
  simp [opposites]

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (σ : Sign)
    {b : Space × Sphere → E} (hb : Bounded b) (P : Partitions) (B : ℝ)

structure P1 (D₀ : ℝ) : Prop where
  band_width : 2 ≤ B
  nonneg : 0 ≤ D₀
  bound : ∀ {Λ : ℝ} (hΛ : 1 ≤ Λ) (ν : Sphere) {f : D}, f ∈ band Λ B →
    AngleSupport f (cap ν (P.C * (width hΛ).val)) →
    extended (a.T σ hb f) ≤ ENNReal.ofReal D₀ * ‖f.val‖ₑ

structure Tangent (Λ d A : ℝ) (f f' : D) : Prop where
  left : MemLp (a.T σ hb f) 2 volume
  right : MemLp (a.T σ hb f') 2 volume
  bound : ‖pair (a.T σ hb f) (a.T σ hb f')‖ ≤ A * K₁ Λ d * ‖f.val‖ * ‖f'.val‖

structure P2 (L : ℕ) (A : ℝ) : Prop where
  band_width : 2 ≤ B
  valid : P.valid L
  nonneg : 0 ≤ A
  tangent : ∀ {Λ : ℝ} (hΛ : 1 ≤ Λ) {f : D}, f ∈ band Λ B →
    ∀ i j : P.Label (width hΛ), i.1 = j.1 →
    L * (width hΛ).val < P.separation (width hΛ) i j →
    Tangent a σ hb Λ (P.separation (width hΛ) i j) A
      (P.piece (width hΛ) i f) (P.piece (width hΛ) j f)

structure P3 (L : ℕ) (A : ℝ) : Prop where
  band_width : 2 ≤ B
  valid : P.valid L
  nonneg : 0 ≤ A
  tangent : ∀ {Λ : ℝ} (hΛ : 1 ≤ Λ) {f : D}, f ∈ band Λ B →
    ∀ i j : P.Label (width hΛ), i.1 ≠ j.1 → P.far (width hΛ) L i j →
    Tangent a σ hb Λ (P.separation (width hΛ) i j) A
      (P.piece (width hΛ) i f) (P.piece (width hΛ) j f)

structure P4 (L₁ : ℝ) : Prop where
  band_width : 2 ≤ B
  nonneg : 0 ≤ L₁
  mem : ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {f : D}, f ∈ band Λ B → ∀ z ∈ P.opposites,
    MemLp (a.M plus (P.coarse z.1 f)) 2 volume ∧ MemLp (a.M plus (P.coarse z.2 f)) 2 volume
  bound : ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {f : D}, f ∈ band Λ B →
    ‖∑ z ∈ P.opposites, pair (a.M plus (P.coarse z.1 f)) (a.M plus (P.coarse z.2 f))‖ ≤
      L₁ * ‖f.val‖ ^ 2

structure P5 (Dlow : ℝ) : Prop where
  nonneg : 0 ≤ Dlow
  bound : ∀ {f : D}, BallSupport f 2 →
    extended (a.T σ hb f) ≤ ENNReal.ofReal Dlow * ‖f.val‖ₑ

structure P6 {c : Space × Sphere → ℂ} (hc : Bounded c) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  mem : ∀ f : D, ∀ j, MemLp (a.T σ hc (block j f)) 2 volume
  bound : ∀ f : D, ∀ j k l : ℕ, k < j → 6 * l < j - k →
    ‖pair (a.T σ hc (block j f)) (a.T σ hc (block k f))‖ ≤
      R * ((2:ℝ) ^ l)⁻¹ * ‖(block j f).val‖ * ‖(block k f).val‖

structure P8 (ε C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ {R : ℝ}, 1 ≤ R → ∀ {f : D}, BallSupport f R →
    extended (a.M plus f - inverse f) ≤ ENNReal.ofReal (C * ε * R^((5:ℝ)/2)) * ‖f.val‖ₑ

end Curvature.Initial.ScalarAssembly
