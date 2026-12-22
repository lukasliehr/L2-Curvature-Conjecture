import Curvature.Initial.OverlapCoefficients.Chart
import Curvature.Initial.OverlapCoefficients.Spatial
import Curvature.Initial.SelectedStrip.Basic

/-!
# Coefficient derivatives throughout the overlap shell

Lemma 72.19 (`st:fd096-2:overlap-coefficients`). The smallness
threshold is fixed before the derivative order. Each constant works
on every chart core, for the full joint tensor of partial derivatives
through that order. The spatial consequence is valid in arbitrary
fixed orthogonal axes.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Parabolic.Graph (Plane)
open Extension.Classical (Choices Setup)
open Annulus (Parameters)
open SpatialRemainders (Source)
open Local.Rotation (Index)
open RotationCharts (coords)

variable {c : Choices} {S : Setup c} {p : Parameters S}

theorem uniform (P : SelectedStrip.Preparation p) :
    ∃ η₀ ∈ Ioc (0:ℝ) 1, ∃ L₀ : ℕ → ℝ, (∀ n, 1 ≤ L₀ n) ∧
      ∀ d : SelectedStrip.Datum P, 0 < d.ε → d.ε ≤ η₀ →
      ∀ (i : Index) (u : Plane), u ∈ coords i → ∀ z : Source,
        5/8 < ‖position z‖ → ‖position z‖ < 2 → ‖z.2.2‖ ≤ 1/2 →
        ∀ n : ℕ, Chart d.g d.k i (z,u) n (L₀ n) d.ε :=
  ⟨threshold p,threshold_mem p,L p,L_one p,fun d _ hs i _ hu _ hx hy hp n =>
    estimate d.input hs i hu ⟨hx,hy⟩ hp n⟩

end Curvature.Initial.OverlapCoefficients
