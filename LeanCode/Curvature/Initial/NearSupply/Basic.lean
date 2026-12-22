import Curvature.Initial.NearSupply.Expansion

/-!
# Uniform row and pair estimates for separated directions

A single parameter tuple records precisely the fixed constants.
The frequency scale, the amplitudes, both sizes and the actual
cap pair vary after these constants have been chosen. The center
count is absent.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NearSupply
open Angular (Sphere Space)
open Parabolic.Graph (Ambient)
open DiagonalCaps (pairing)
open StructuredSymbol (Pair)
open CapTests (Tests)
open Rows (Row)
open RowDecomposition (row ratio bulkSize traceSize)
open CompactPair (output adjoint frequencies kernel I)
open Differentiate (normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

structure Parameters where
  C₀ : ℝ
  c : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  C₁ : ℝ
  R₀ : ℝ
  K : ℝ
  Cco : ℝ
  Ctr : ℝ
  cT : ℝ

structure For (a : Parameters) (P : Pair) : Prop where
  tests : Tests P a.K a.Cco a.cT
  C₀ : P.caps.C₀ = a.C₀
  c : P.caps.c = a.c
  c₀ : P.c₀ = a.c₀
  c₁ : P.c₁ = a.c₁
  c₂ : P.c₂ = a.c₂
  C₁ : P.C₁ = a.C₁
  R₀ : P.G.R₀ = a.R₀
  Ctr : P.Ctr = a.Ctr

def factor (P : Pair) :=
  P.caps.Λ⁻¹ * P.d⁻¹ ^ 2 * (bulkSize P * √(ratio P) + traceSize P)

theorem factor_nonneg (P : Pair) : 0 ≤ factor P := by
  have hd := P.d_pos
  have he := P.ε_pos
  have hf := P.nonneg
  have hD := zero_lt_one.trans_le P.size
  have hl := P.caps.Λ_pos
  unfold factor bulkSize traceSize RowDecomposition.size StructuredSymbol.F
  positivity

def RowsBound (a : Parameters) : Prop :=
  ∀ R : Row, ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pair, For a P →
    ∀ (f : P.pair.left.inputs) (g : P.pair.right.inputs),
      Integrable (kernel P f g (row P R)) ((frequencies P).prod P.G.volumeG) ∧
      ‖I P f g (row P R)‖ ≤ C * factor P * ‖f.val‖ * ‖g.val‖

def Bound (a : Parameters) (C L : ℝ) : Prop :=
  ∀ P : Pair, For a P → L * P.caps.scale ≤ P.d →
    ∀ (f : P.pair.left.inputs) (g : P.pair.right.inputs),
      MemLp (output P.pair.left P.G P.b.value f) 2 P.G.volumeG ∧
      MemLp (output P.pair.right P.G P.c.value g) 2 P.G.volumeG ∧
      ‖pairing P.G (output P.pair.left P.G P.b.value f) (output P.pair.right P.G P.c.value g)‖ ≤
        C * factor P * ‖f.val‖ * ‖g.val‖

end Curvature.Initial.NearSupply
