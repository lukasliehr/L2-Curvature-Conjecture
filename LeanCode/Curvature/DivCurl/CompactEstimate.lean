import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Scalar form of the compact estimates

Corollary 135.9, `lem:divcurl:spacetime` (part20.tex, lines 2742–2748).
The scalar fields are the lengths of the second form, its covariant
derivative and spacetime curvature. All four finite norms in the
inequalities refer to the displayed weighted functions.
-/

open MeasureTheory

namespace Curvature.DivCurl

/-- Compact bounds with finiteness of every norm before passage to reals. -/
structure CompactEstimate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K G R ψ dψ : X → ℝ) : Prop where
  gradient : MemLp (fun x => ψ x * G x) 2 μ
  square : MemLp (fun x => ψ x * K x ^ 2) 2 μ
  curvature : MemLp (fun x => ψ x * R x) 2 μ
  error : MemLp (fun x => dψ x * K x) 2 μ
  bounds :
    let b := lpNorm (fun x => ψ x * R x) 2 μ
    let d := lpNorm (fun x => dψ x * K x) 2 μ
    let A := d ^ 2 + 5 / 8 * b ^ 2
    lpNorm (fun x => ψ x * G x) 2 μ ≤ Real.sqrt A + d ∧
    lpNorm (fun x => ψ x * K x ^ 2) 2 μ ≤ Real.sqrt (2 * A)

end Curvature.DivCurl
