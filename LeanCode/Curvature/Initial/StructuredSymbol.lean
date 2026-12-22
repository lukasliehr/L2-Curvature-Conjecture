import Curvature.Initial.StructuredSymbol.Bounds
import Curvature.Initial.DiagonalCaps.Operator

/-!
# Structured symbols for a pair of caps

Definition `st:initial-dd:symbol`. The two sides use their own
spectral subspaces and both powers of the lapse. The original
tests have prefactor one. Keeping the prefactor explicit also
permits the normalized tests with only one side per symbol.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StructuredSymbol
open DiagonalCaps (Geometry Caps Side)
open Inversion (Amplitude)

variable {A : Caps}

def weighted (G : Geometry) (b : Symbol G.R₀) (j : ℕ) : Amplitude :=
  fun z => b.value z * (G.a z.2 z.1 : ℂ)^j

def S2 (G : Geometry) (b : Symbol G.R₀) (D scale C₂ : ℝ) (s : Side A) : Prop :=
  ∀ j : ℕ, j ≤ 1 → s.CapBound G scale (C₂ * D) (weighted G b j)

structure Tests (G : Geometry) (b : Symbol G.R₀) (D E scale C₂ : ℝ)
    (P : DiagonalCaps.Pair A) : Prop where
  size : 1 ≤ D
  nonneg : 0 ≤ E
  bound : S1 G b D
  left : S2 G b D scale C₂ P.left
  right : S2 G b D scale C₂ P.right
  derivative : S3 G b E

abbrev Structured (G : Geometry) (b : Symbol G.R₀) (D E C₂ : ℝ) (P : DiagonalCaps.Pair A) :=
  Tests G b D E 1 C₂ P

theorem one_S2 {G : Geometry} {s : Side A} {scale C₂ : ℝ} (h : s.C1 G scale C₂) :
    S2 G (Symbol.one G.R₀) 1 scale C₂ s := by
  intro j hj
  unfold weighted
  simpa only [Symbol.one_value,one_mul,mul_one] using h j hj

theorem one_tests {G : Geometry} {P : DiagonalCaps.Pair A} {scale C₂ : ℝ}
    (hl : P.left.C1 G scale C₂) (hr : P.right.C1 G scale C₂) :
    Tests G (Symbol.one G.R₀) 1 0 scale C₂ P :=
  ⟨le_rfl,le_rfl,one_S1 G,one_S2 hl,one_S2 hr,one_S3 G⟩

theorem one_structured {G : Geometry} {P : DiagonalCaps.Pair A} {C₂ : ℝ}
    (hl : P.left.C1 G 1 C₂) (hr : P.right.C1 G 1 C₂) :
    Structured G (Symbol.one G.R₀) 1 0 C₂ P :=
  one_tests hl hr

theorem F_one (ε : ℝ) : F ε 1 0 = ε := by simp [F]

end Curvature.Initial.StructuredSymbol
