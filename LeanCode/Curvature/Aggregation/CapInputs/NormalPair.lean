import Curvature.Aggregation.CapInputs.Pairing

/-!
# Inputs for the compact normal row

Definition `st:fm144-2:normal-input`. On the slab of the first-geometry data and on either cap, the
own norms of `Lf` and of its spatial gradient, the spatial gradient of `f` on the sections and the
face measure of the support of the cutoff are bounded. The caps of `Lf` lose at most `Λ^(5/12)`, and
the caps of `f` are bounded on the slices at the two ends `t = 0, S`. One constant `K_b` serves all
scales, powers, centres, spectral data and ranks.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame rank)

variable {S Kg : ℝ}

namespace ChartedSlab

variable (G : ChartedSlab S Kg)

/-- The derivative `Lf` along the null generator `L_ω = T + N_ω`. -/
def nullD (θ : Sphere) (f : Event → ℝ) (q : Event) : ℝ :=
  NormalSlab.diff (Time.Domain.closedInterval G.pos) f q (G.phase.L q θ)

/-- The length of the spatial gradient `∇f`, in all directions of the slice. -/
def gradient (f : Event → ℝ) (q : Event) : ℝ := G.slab.length q (G.slab.grad q f)

end ChartedSlab

/-- The constants of the normal row. `Kb` is the bound `K_b`. -/
structure NormalConstants extends GeometryConstants where
  Kb : ℝ
  one_le_Kb : 1 ≤ Kb

/-- The bounds on one cap, with the fields of the angle in all slots. The weights
`D_k = C (A c_*)^k (1+k)⁴` and the mass are those of the original datum `v`, also if the mass
vanishes, and the caps have the radial data `v_i = (Λ/λ)^i v` with `i = 0,1`. -/
structure ChordCap.NormalBounds {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ}
    (c : ChordCap G h K) (F : SymbolData G) (A C Kb : ℝ) : Prop where
  /-- `‖Lf‖_{own,2} + ‖∇Lf‖_{own,3/2}`. -/
  null : G.own c.cap 2 (fun q θ => G.nullD θ (fun q => F.f q θ) q) +
    G.own c.cap (3 / 2) (fun q θ => G.gradient (G.nullD θ fun q => F.f q θ) q) ≤
      ENNReal.ofReal (Kb * F.e)
  /-- `‖∇f(t)‖_{L²}` on all sections, for the area `dA_t`. -/
  gradient_section : ∀ t ∈ Icc 0 S, ∀ v, ∀ θ ∈ c.cap,
    eLpNorm (fun x => G.gradient (fun q => F.f q θ) (t,x)) 2 (G.area t v θ) ≤
      ENNReal.ofReal (Kb * F.e)
  /-- The measure `dt dA_t` of the support of `χ₀` on every face. -/
  cutoff : ∀ v, ∀ θ ∈ c.cap,
    ∫⁻ q, {q : Event | q.2 ∈ tsupport F.χ₀}.indicator 1 q ∂G.face v θ ≤ ENNReal.ofReal Kb
  /-- The caps of `Lf` in the slab. -/
  null_cap : ∀ (e : SliceFrame G.slab), ∀ i ∈ Icc (0:ℤ) 1, ∀ k : ℕ,
    eLpNorm (c.signed e (-i) k fun q θ => ((G.nullD θ (fun q => F.f q θ) q : ℝ) : ℂ)) 2 G.dV ≤
      ENNReal.ofReal (Kb * rank A C h.c k * F.e * c.γ * h.Λ ^ (5 / 12 : ℝ))
  /-- The caps of `f` on the two end slices. -/
  end_cap : ∀ (e : SliceFrame G.slab), ∀ i ∈ Icc (0:ℤ) 1, ∀ k : ℕ, ∀ t ∈ ({0,S} : Set ℝ),
    eLpNorm (fun x => c.signed e (-i) k F.symbol (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) ≤
      ENNReal.ofReal (Kb * rank A C h.c k * F.e * c.γ)

/-- The normal data on the cap pair of `st:fm144-1:geometry-cap-input`. -/
structure NormalPair (κ : NormalConstants) (G : ChartedSlab S Kg) extends
    GeometryPair κ.toGeometryConstants G where
  normal : ∀ m, (cap m).NormalBounds symbol κ.A κ.C κ.Kb

/-- The data with the roles of the centres exchanged. -/
def NormalPair.swap {κ : NormalConstants} {G : ChartedSlab S Kg} (P : NormalPair κ G) :
    NormalPair κ G where
  toGeometryPair := P.toGeometryPair.swap
  normal m := P.normal m.rev

end Curvature.Aggregation.CapInputs
