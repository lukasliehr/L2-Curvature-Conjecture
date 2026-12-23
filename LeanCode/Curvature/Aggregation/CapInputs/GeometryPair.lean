import Curvature.Aggregation.CapInputs.Fields

/-!
# First-geometry data on the cap pair

Definition `st:fm144-1:geometry-cap-input`. The scalar cap pair lives on a smooth maximal vacuum
normal product. The normals of the two caps have nonnegative inner products and chords comparable
with those of the angles, and the scaled distance of the centres is at least `r_*`. The five items
are bounds on one cap. The Borel split of the trace-free shear is a parameter there, so that the two
caps share one split, whose centre values are compared in `L⁶`. The constants are parameters,
chosen before the scale, the power, the centres and the data.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (BorelTensor SliceFrame hatSlots tensorLength)

/-- The constants of the first-geometry data. `r₀` is the lower bound `r_*` of the scaled distance
of the centres, and `K₁` bounds the fields. -/
structure GeometryConstants extends PairConstants where
  r₀ : ℝ
  one_le_r₀ : 1 ≤ r₀
  K₁ : ℝ
  one_le_K₁ : 1 ≤ K₁

variable {S Kg : ℝ}

/-- The bounds of the five items on one cap, for every angle of the closed cap and every face of it.
The norms `L^∞_y L²_t` and `L²_y L^∞_t` on a face use the chart of its angle, those of the centre
use the chart of the centre. -/
structure ChordCap.GeometryBounds {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ}
    (c : ChordCap G h K) (F : SymbolData G) (K₁ : ℝ) (X Y : Event → Sphere → Tensor Space 0 2) :
    Prop where
  /-- Item (1), `‖C_ω‖_{L^∞_y L²_t}` for `C = τ, χ, d` on every face. -/
  face : ∀ C ∈ ({.tau,.chi,.d} : Set CapField), ∀ θ ∈ c.cap, ∀ v,
    (G.charts.chart θ).faceQ v (fun q => G.size C q θ) ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (1), the norm `L^∞_z L²_t` at the centre. -/
  centre : ∀ C ∈ ({.tau,.chi,.d} : Set CapField),
    (G.charts.chart c.ν).Q (fun q => G.size C q c.ν) ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (1), `‖C_ω - C_ν‖_{own,2}`. -/
  increment : ∀ C ∈ ({.tau,.chi,.d} : Set CapField),
    G.own c.cap 2 (fun q θ => G.increment C q θ c.ν) ≤ ENNReal.ofReal (K₁ * F.η * c.datum.δ)
  /-- Item (1), the pointwise bound of `τ`. -/
  trace : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |PhaseSlab.tau G.phase q θ| ≤ K₁ * F.η
  /-- Item (1), the split `χ - τΠ/2 = X^o + Y^o` at every angle of the cap. -/
  borel_X : BorelTensor (Time.Domain.closedInterval G.pos) c.cap fun q θ => (X q θ,0)
  borel_Y : BorelTensor (Time.Domain.closedInterval G.pos) c.cap fun q θ => (Y q θ,0)
  sum : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, hatSlots G.phase q θ = (X q θ + Y q θ,0)
  small : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
    tensorLength G.slab q (X q θ,0) ≤ K₁ * F.η
  split : ∀ θ ∈ c.cap, eLpNorm (fun q => tensorLength G.slab q (Y q θ - Y q c.ν,0)) 4 G.dV ≤
    ENNReal.ofReal (K₁ * F.η * c.datum.δ)
  /-- Item (2), `‖χ₀(ζ_ω - ζ_ν)‖_{own,2}` with the respective projections. -/
  torsion : G.own c.cap 2 (fun q θ => F.χ₀ q.2 * G.increment .zeta q θ c.ν) ≤
    ENNReal.ofReal (K₁ * F.η * √c.datum.δ)
  /-- Item (2), the norms `L^∞_z L²_t` of `ζ` and `k₁` at the centre. -/
  torsion_centre : (G.charts.chart c.ν).Q (fun q => G.size .zeta q c.ν) +
    (G.charts.chart c.ν).Q (fun q => G.size .k₁ q c.ν) ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (3), the own norms of `τ, χ, d, ζ, α, k`. -/
  own : ∀ C ∈ ({.tau,.chi,.d,.zeta,.alpha,.k} : Set CapField), ∀ d ∈ ({2,4,6} : Set ℝ≥0∞),
    G.own c.cap d (G.size C) ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (3), the bulk norm of `k` and the supremum of `𝔞 = ∇ log n`. -/
  bulk : eLpNorm (fun q => Canonical.len G.slab q (two (G.slab.k q))) 6 G.dV +
    (⨆ q ∈ {q : Event | q.1 ∈ Icc 0 S}, ‖G.lapseSlope q‖ₑ) ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (3), the initial trace of `χ` on every face. -/
  initial : ∀ θ ∈ c.cap, ∀ v, eLpNorm (fun x => G.size .chi (0,x) θ) 4 (G.area 0 v θ) ≤
    ENNReal.ofReal (K₁ * F.η)
  /-- Item (3), the ray derivative `D_t^scr χ`. -/
  ray : G.own c.cap 2 G.rayChi ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (4), the own `L²` norms of `Nτ, d_Pτ, ∇_Pχ, ∇_Pζ, d_P(k(N,N))`. -/
  slope : ∀ Z : SlopeField, G.own c.cap 2 (G.slope Z) ≤ ENNReal.ofReal (K₁ * F.η)
  /-- Item (5), `‖d_Pf‖_{L²_y L^∞_t}` on every face. -/
  symbol_ray : ∀ θ ∈ c.cap, ∀ v,
    (G.charts.chart θ).faceR v (fun q => G.gradP θ (fun q => F.f q θ) q) ≤
      ENNReal.ofReal (K₁ * F.e)
  /-- Item (5), the own `L²` norms of `d_Pf` and `Nf`. -/
  symbol_section : G.own c.cap 2 (fun q θ => G.gradP θ (fun q => F.f q θ) q) ≤
    ENNReal.ofReal (K₁ * F.e)
  symbol_normal : G.own c.cap 2 (fun q θ => G.normalD θ (fun q => F.f q θ) q) ≤
    ENNReal.ofReal (K₁ * F.e)

/-- The first-geometry data on the cap pair. The slab is a maximal vacuum slab, `e` is one Borel
orthonormal frame of the slices, which does not depend on the angles, and `X`, `Y` split the
trace-free shear at the angles of both caps. The margin contains only `K`, `A`, `c_*` and `r_*`. -/
structure GeometryPair (κ : GeometryConstants) (G : ChartedSlab S Kg) extends
    ScalarPair κ.toPairConstants G where
  vacuum : G.slab.Vacuum
  maximal : G.slab.Maximal
  frame : SliceFrame G.slab
  margin : 6 * (2 * max 1 (max κ.A κ.K)) * spectral.c / κ.r₀ ≤ (100 * κ.K ^ 3)⁻¹
  far : κ.r₀ ≤ toScalarPair.r
  sign : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ (cap 0).cap, ∀ θ' ∈ (cap 1).cap,
    0 ≤ Canonical.s G.phase q θ θ'
  chord : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ (cap 0).cap ∪ (cap 1).cap,
    ∀ θ' ∈ (cap 0).cap ∪ (cap 1).cap, κ.K⁻¹ * ‖θ.val - θ'.val‖ ≤ Canonical.gap G.phase q θ θ' ∧
      Canonical.gap G.phase q θ θ' ≤ κ.K * ‖θ.val - θ'.val‖
  X : Event → Sphere → Tensor Space 0 2
  Y : Event → Sphere → Tensor Space 0 2
  geometry : ∀ m, (cap m).GeometryBounds symbol κ.K₁ X Y
  centres : eLpNorm (fun q => tensorLength G.slab q (Y q (cap 0).ν - Y q (cap 1).ν,0)) 6 G.dV ≤
    ENNReal.ofReal (κ.K₁ * symbol.η * toScalarPair.gap)

end Curvature.Aggregation.CapInputs
