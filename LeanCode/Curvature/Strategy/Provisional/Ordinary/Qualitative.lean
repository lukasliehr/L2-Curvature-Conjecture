import Curvature.Strategy.Provisional.Ordinary.GraphPaths
import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds

/-!
# Qualitative records of a transported prefix

Definition `st:fd152-4:paths`. The graph and angular charts arise from the cap maps
`x ↦ (v_σ(0,x),proj_{ω^⊥}x)` and `x ↦ (v_σ(0,x),d_ωv_σ(0,x))` by transport with the flow of `nV`.
They have some finite comparison for all times, signs and angles, the curvature paths in the graph
labels and finite maximal norms of `(χ,ζ,d_Pτ,μ,Bb)` on every face. No bound is asserted.
-/

open MeasureTheory Set
open scoped Curvature.Optical.Slab ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)

variable {S Λ : ℝ} {T : TransportedDatum S}

/-- The inverses of both charts at time t are the cap maps after the inverse flow of `nV`. -/
theorem LabelCharts.transported_caps {h : UniformDatum T Λ} (L : LabelCharts h) (σ : Sign)
    (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    (L.graphChart σ θ).inverse (t,x) =
        graphLabels T σ (L.plane σ θ) (h.back σ θ (t,x)) ∧
      (L.angularChart σ θ).inverse (t,x) =
        angularLabels T σ (L.round σ θ) (0,h.back σ θ (t,x)) :=
  ⟨L.graph_symm σ θ t ht x,
    (L.angular_symm σ θ t ht x).trans (angularLabels_back h σ (L.round σ θ) ht x)⟩

/-- **Definition** `st:fd152-4:paths`. The transported charts of a prefix in the oriented graph
bases, with a finite comparison independent of the time, sign and angle, the curvature paths of
`st:fd152-2:graph-paths` and finite norms `S_g(F)` and `S_a(F)` on every face. -/
structure QualitativeRecord (h : UniformDatum T Λ) (o : T.slab.Oriented) extends
    PrefixLabels h o where
  comparison : ∃ D : ℝ, toPrefixLabels.Comparison D
  paths : toPrefixLabels.Paths
  graph_finite : ∀ σ θ c, (toLabelCharts.graphChart σ θ).fiveMaxima c S < ⊤
  angular_finite : ∀ σ θ c, (toLabelCharts.angularChart σ θ).fiveMaxima c S < ⊤

namespace FaceChart

variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) (c r : ℝ)

/-- Finiteness of the sum is finiteness of each of the five norms. -/
theorem fiveMaxima_lt_top : C.fiveMaxima c r < ⊤ ↔
    C.maxNorm c r (fieldLength T σ θ (chiField T σ θ)) < ⊤ ∧
      C.maxNorm c r (fieldLength T σ θ (zetaField T σ θ)) < ⊤ ∧
        C.maxNorm c r (fieldLength T σ θ (dTauField T σ θ)) < ⊤ ∧
          C.maxNorm c r (fieldLength T σ θ (massField T σ θ)) < ⊤ ∧
            C.maxNorm c r (fieldLength T σ θ (incomingField T σ θ)) < ⊤ := by
  simp only [fiveMaxima,ENNReal.add_lt_top,and_assoc]

end FaceChart

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The qualitative records of prefix inputs, for the normal comparison `Λ` of the labels. -/
abbrev Inputs.Qualitative (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) :=
  QualitativeRecord (I.uniformDatum hc) I.orientation

end Curvature.Strategy.Provisional
