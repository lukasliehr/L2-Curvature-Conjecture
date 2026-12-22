import Curvature.Initial.CapSupply.Scalar

/-!
# The normalized cap tests on each diagonal side

The packet and diagonal definitions choose different Borel
representatives. The representative-independence identity identifies
their outputs pointwise, with the unitary factor inserted exactly
once. The interval on this side need only lie in the prescribed band.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open DiagonalCaps (Side Caps)

variable {P : Parameters} {ε : ℝ} (I : Input P ε) {A : Caps} (S : Side A)

theorem width_eq (A : Caps) : (width A.frequency).val = A.scale := by
  change A.Λ ^ (-(1/2:ℝ)) = _
  rw [Real.rpow_neg A.Λ_pos.le,← Real.sqrt_eq_rpow]
  rfl

theorem side_input (f : S.inputs) :
    S.includeInput f ∈ band A.Λ A.C₀ ∧
    AngleSupport (S.includeInput f) (cap S.center (A.c * (width A.frequency).val)) := by
  rw [width_eq]
  have h : ∀ᵐ ξ ∂volume, ξ ∉ S.spectral → f.val ξ = 0 := f.property
  exact ⟨h.mono fun _ he hn => he (fun hs => hn (S.norm_bounds hs)),
    h.mono fun _ he hn => he (fun hs => hn hs.2)⟩

theorem normalized {b : Amplitude} (hb : Bounded b) (f : S.inputs) :
    I.phase.T plus hb (S.includeInput f) = normalization • S.T I.geometry b f := by
  rw [S.T_normalized I.geometry hb f]
  change Bounds.integral (Inversion.p I.u plus) b (S.includeInput f).val =
    Bounds.integral I.u b (S.includeInput f).val
  rw [Inversion.p,Optical.NormalData.signed_plus]

theorem output_eq {b : Amplitude} (hb : Bounded b) (f : S.inputs) :
    S.output I.geometry normalization b f =
      eLpNorm (I.phase.T plus hb (S.includeInput f)) 2 I.geometry.volumeG := by
  rw [normalized I S hb f]
  rfl

theorem side_trace (b : Amplitude) :
    I.phase.leafSup plus b (cap S.center (A.c * (width A.frequency).val)) =
      S.traceNorm I.geometry b := by
  rw [width_eq,leaf_eq]
  rfl

theorem side_C2 :
    S.C2 I.geometry normalization (coCost A.C₀ A.c) := by
  intro b hb hG f
  rw [output_eq I S hb f]
  obtain ⟨hf,hs⟩ := side_input S f
  have hh : A.c * (width A.frequency).val ≤ 1/4 := by rw [width_eq]; exact A.small
  have he := trace_bound I A.radius A.frequency hh hf hs hb (by rw [side_trace]; exact hG)
  rw [side_trace,width_eq] at he
  exact he

theorem side_cap {b₀ : Sphere → ℂ} {r : Amplitude} {V : ℝ} (H : Symbol b₀ r V) :
    S.CapBound I.geometry normalization (scalarCost P A.C₀ A.c * V) (amplitude b₀ r) := by
  intro f
  rw [output_eq I S H.bounded f]
  obtain ⟨hf,hs⟩ := side_input S f
  have hh : A.c * (width A.frequency).val ≤ 1/4 := by rw [width_eq]; exact A.small
  exact scalar_bound I A.width A.radius A.frequency hh hf hs H

end Curvature.Initial.CapSupply
