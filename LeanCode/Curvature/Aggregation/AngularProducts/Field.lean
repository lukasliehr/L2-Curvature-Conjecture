import Curvature.Aggregation.AngularProducts.Choices
import Curvature.Aggregation.AngularProducts.Constants

/-!
# Field (4) of a prepared prefix, the ordered products

Definition `st:angular:products`. The predicate contains the ordinary face data and the section
field at the same `K_f`, one interval of physical labels for all symbols, the individual bounds on
every closed cap, also without a partner, and the volume `L⁶` bound of the split for both orders of
every separated pair. All caps and pairs use one split `X^o, Y^o` of the trace-free shear, the same
product, phase, charts, cutoff and spectral data, and constants fixed before the prefix. The own
norms are suprema over the angles considered and all levels of the norms with `dt dA_t`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (CapField)
open Optical.NormalData (Event)
open PrefixData (gradientLength secondLength slopeLength slopeScreen)
open TransportCap (tensorLength)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- The sum of the five norms of the lapse row for `G = d_P log b` on the whole faces,
`‖G‖_{own,6} + sup ‖G‖_{L⁴(P)} + ‖∇_PG‖_{own,2} + ‖k‖_{L⁶(dV)} + ‖∇log n‖_∞`. -/
def SignedPrefix.slopeSum (X : SignedPrefix C S η) : ℝ≥0∞ :=
  X.charted.own univ 6 (fun q θ => slopeLength X.phase θ q) +
    (⨆ t ∈ Icc 0 S, ⨆ v : ℝ, ⨆ θ : Sphere,
      eLpNorm (fun x => slopeLength X.phase θ (t,x)) 4 (X.area t v θ)) +
    X.charted.own univ 2 (fun q θ => slopeScreen X.phase θ q) +
    eLpNorm (secondLength X.datum.slab) 6 X.dV +
    ⨆ q ∈ Icc 0 S ×ˢ (univ : Set Space),
      ‖gradientLength X.datum.slab (fun q => Real.log (X.datum.slab.n q)) q‖ₑ

/-- The individual requirements on the closed cap of one centre. They are imposed for every centre
of `Γ(Ω)`, also without a partner. The four records use the same centre, weight, cutoff, split and
datum `h₀`, and the masses of `h₀`. -/
structure CapBounds (κ : ProductConstants) {X : SignedPrefix C S η} {lo hi : ℝ}
    (I : X.LabelInterval lo hi) (hK : X.ComparedAt κ.Ktr) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ κ.Ksh)
    (Xo Yo : Event → Sphere → Tensor Space 0 2) (s : CapChoice X) : Prop where
  /-- The chord bounds on the cap for the constants of the lapse row and the transport record. -/
  chord : s.Chord κ.single.K
  chord_transport : s.Chord κ.Ktr
  /-- The record of `st:fm139-1:transport-data` at the size `η`, with the radial inputs
  `(λ/Λ)^ρ h₀`, `ρ = -2,…,1`, and the fixed prefactor of its four radial estimates. -/
  transport : (s.transportCap hK chord_transport).Physical (X.localizerAt κ.one_le_Ksh hχ)
    Xo Yo κ.A₀ κ.C₀
  /-- The lapse row, the cap data of `st:fm137-1:physical-cap-input`. -/
  lapse : (s.chordCap κ.single.one_le_K chord).Estimates (κ := κ.single) (I.symbol s.r)
  /-- The bounds of `st:fm144-1:scalar-cap-input` with the base `A` of the section field. -/
  scalar : (s.chordCap κ.single.one_le_K chord).ScalarBounds (I.symbol s.r) κ.A κ.C
  /-- The five items of `st:fm144-1:geometry-cap-input` with `K₁` and the split of the transport
  record. -/
  geometry : (s.chordCap κ.single.one_le_K chord).GeometryBounds (I.symbol s.r) κ.K₁ Xo Yo
  /-- The bounds of `st:fm144-2:normal-input` for the summed normal seed. -/
  normal : (s.chordCap κ.single.one_le_K chord).NormalBounds (I.symbol s.r) κ.A κ.C κ.Kb

/-- **Definition** `st:angular:products`. Field (4) of a signed prefix with the constants `κ`, the
split `X^o, Y^o` of the trace-free shear and the interval `[lo,hi]` of physical labels. -/
structure ProductField (κ : ProductConstants) (X : SignedPrefix C S η)
    (Xo Yo : Event → Sphere → Tensor Space 0 2) (lo hi : ℝ) : Prop where
  /-- The threshold of the pairs is `r_*`. -/
  threshold : κ.r₀ = C.caps.r
  /-- The ordinary faces, and the section and separation data at the same `K_f`, with
  `K_f ≤ K_ch ≤ A` and the margins of `c_*`. -/
  face : X.FaceInput κ.Kf κ.Raff
  single : SectionField X κ.Kf κ.K κ.A
  /-- The comparison constant of the transport records and the bound `K_sh` of `∂χ₀`. -/
  compared : X.ComparedAt κ.Ktr
  cutoff : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ κ.Ksh
  /-- One bounded closed interval of physical labels, with the prescribed bound of its length. -/
  interval : X.LabelInterval lo hi
  length : hi - lo ≤ κ.ℓ
  /-- `|f| ≤ K_f e`. -/
  bounded : ∀ (r : ℕ) (q : Event), q.1 ∈ Icc 0 S → ∀ θ, |X.f r q θ| ≤ κ.Kf * X.e r
  /-- The lapse row for `G = d_P log b` on the whole faces. -/
  slopes : X.slopeSum ≤ ENNReal.ofReal (κ.Kf * η)
  /-- On every own face the `L²`, `L⁴` and `L⁶` norms of `τ, χ, ζ, k₁, d, k, ∇_NN`. -/
  own : ∀ Z : CapField, ∀ d ∈ ({2,4,6} : Set ℝ≥0∞),
    X.charted.own univ d (X.charted.size Z) ≤ ENNReal.ofReal (κ.K₁ * η)
  /-- The individual bounds, for all `p,j,Ω,h₀` and every centre of `Γ(Ω)`. -/
  caps : ∀ s : CapChoice X, CapBounds κ interval compared cutoff Xo Yo s
  /-- The volume `L⁶` bound of `Y^o_ν - Y^o_ν'`, for both orders of every separated pair. -/
  centres : ∀ o : PairChoice X,
    eLpNorm (fun q => tensorLength X.datum.slab q (Yo q (o.ν 0) - Yo q (o.ν 1),0)) 6 X.dV ≤
      ENNReal.ofReal (κ.K₁ * η * ‖(o.ν 0 : Space) - o.ν 1‖)
  /-- `‖∇f(t)‖_{L²(P,dA_t)} ≤ C_sec e` for the full spatial gradient, on every section and also at
  both time faces. -/
  gradient : ∀ (r : ℕ) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => X.charted.gradient (fun q => X.f r q θ) (t,x)) 2 (X.area t v θ) ≤
      ENNReal.ofReal (κ.Csec * X.e r)
  /-- `‖d_Pf‖_{L²_y L^∞_t} ≤ C_sec e` in the transported labels of every face. -/
  ray : ∀ (r : ℕ) (θ : Sphere) (v : ℝ), (X.charted.charts.chart θ).faceR v
    (fun q => X.charted.gradP θ (fun q => X.f r q θ) q) ≤ ENNReal.ofReal (κ.Csec * X.e r)

end Curvature.Aggregation
