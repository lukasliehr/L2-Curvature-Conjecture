import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.Buffer.AntipodalPhase
import Curvature.Optical.Buffer.CapZero
import Curvature.Optical.Buffer.Preparation
import Curvature.Optical.Buffer.UpperTriangle

/-!
# Prepared inputs for the original optical buffers

Definition `st:fm093-2:prepared-buffer`. All choices are made in a `Preparation` before the slab.
The structure `PreparedBuffer` contains the data and the requirements (1) to (5) on one slab. What
the definition derives from them is proved in `Buffer.PreparedSeed` and `Buffer.PreparedExterior`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (sliceVolume)
open NormalData (Ψ Family)
open Exterior (radius)
open Initial.Annulus (CutoffInput)
open Initial.StripSelection (Frame)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The operator norm `‖G_ω - σ‖` for the round metric `σ`. -/
def gramDefect (p : ℝ × Space) (θ : Sphere) : ℝ := ‖B.G p θ - innerSL ℝ‖

theorem gramDefect_nonneg (p : ℝ × Space) (θ : Sphere) : 0 ≤ B.gramDefect p θ := norm_nonneg _

theorem gramDefect_apply (p : ℝ × Space) (θ : Sphere) (v w : planeAt θ) :
    |B.G p θ v w - ⟪v,w⟫| ≤ B.gramDefect p θ * ‖v‖ * ‖w‖ :=
  (B.G p θ - (innerSL ℝ : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ)).le_opNorm₂ v w

/-- Field (1) of a prepared buffer. The normalized charts `(-u₋,-d_ωu₋)` are diffeomorphisms with
differentials close to isometries, and the null lapse, its angular derivative and the Gram form are
close to `1`, `0` and the round metric. -/
structure Normalized (h : ℝ) : Prop where
  diffeo : ∀ t ∈ Icc 0 S, ∀ θ, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ∀ x, e x = -Ψ B.u t θ x
  forward : ∀ t ∈ Icc 0 S, ∀ θ x v,
    ‖fderiv ℝ (fun y => -Ψ B.u t θ y) x v‖ ≤ √(1+110*h) * B.slab.length (t,x) v
  inverse : ∀ t ∈ Icc 0 S, ∀ θ x v,
    B.slab.length (t,x) v ≤ (√(1-110*h))⁻¹ * ‖fderiv ℝ (fun y => -Ψ B.u t θ y) x v‖
  close : ∀ t ∈ Icc 0 S, ∀ x θ,
    |B.b (t,x) θ - 1| + ‖B.db (t,x) θ‖ + B.gramDefect (t,x) θ ≤ 128*h
  chord : ∀ t ∈ Icc 0 S, ∀ x (θ ν : Sphere),
    B.slab.length (t,x) (B.N (t,x) θ - B.N (t,x) ν) ≤ (1+128*h) * ‖(θ : Space) - ν‖

/-- The time derivative `∂_t n`, one sided at the caps. -/
def dn (p : ℝ × Space) : ℝ := derivWithin (fun s => B.slab.n (s,p.2)) (Icc 0 S) p.1

/-- The estimates of field (4) of a prepared buffer for the exterior constants `q` and the envelope
`e`. The `H¹(g_t)` length of `k` is the energy of the Cartesian fields of the slab, and the annular
sizes of `g₀` and `k₀` are the Hölder norms of their coefficients. -/
structure ExteriorBounds (q : Exterior.Parameters) (η : ℝ) (e : ℕ → ℝ) : Prop where
  six : ∀ t ∈ Icc 0 S, MemLp (fun x => 1 - B.slab.n (t,x)) 6 (sliceVolume B.slab t)
  dsix : ∀ t ∈ Icc 0 S, MemLp (fun x => B.dn (t,x)) 6 (sliceVolume B.slab t)
  grad : ∀ t ∈ Icc 0 S,
    MemLp (fun x => B.slab.length (t,x) (B.slab.grad (t,x) B.slab.n)) 2 (sliceVolume B.slab t)
  dgrad : ∀ t ∈ Icc 0 S,
    MemLp (fun x => B.slab.length (t,x) (B.slab.grad (t,x) B.dn)) 2 (sliceVolume B.slab t)
  energy : ∀ t ∈ Icc 0 S, (B.fields e).energy t +
    eLpNorm (fun x => B.slab.length (t,x) (B.slab.grad (t,x) fun z => B.slab.rate z B.slab.n)) 2
      (sliceVolume B.slab t) ≤ ENNReal.ofReal (q.K*η)
  deviation : ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => 1 - B.slab.n (t,x)) ⊤ (sliceVolume B.slab t) ≤ ENNReal.ofReal (q.K*η^2)
  log : ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => B.slab.length (t,x) (B.slab.grad (t,x) fun z => Real.log (B.slab.n z))) ⊤
      (sliceVolume B.slab t) ≤ ENNReal.ofReal (q.K*η)
  nonneg : ∀ j, 0 ≤ e j
  slow : ∀ j, e (j+1) ∈ Icc (q.slow⁻¹ * e j) (q.slow * e j)
  square : ∀ N, ∑ j ∈ Finset.range N, e j^2 ≤ (q.K*η)^2
  initial : ∀ j, 8 ≤ radius j → ∀ m, (B.fields e).initialSize q.α j m ≤
    ENNReal.ofReal (q.A m * (radius j ^ (-(1/2:ℝ)) * e j))

end BufferSlab

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- A prepared buffer for the choices `P` on `[0,S]`, with chart size `h`, smallness `η` and seed
size `I₀`. -/
structure PreparedBuffer (P : Preparation p) (S h η I₀ : ℝ) extends BufferSlab S P.par.Λ where
  h_mem : h ∈ Icc (0:ℝ) (1/1000)
  η_nonneg : 0 ≤ η
  /-- The partner `u₊` of the increasing phase `u = u₋`. -/
  plus : Family
  pair : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), toBufferSlab.u (t,x,θ) = -plus (t,x,-θ)
  frame : SliceFrame slab
  /-- Field (1). -/
  normalized : toBufferSlab.Normalized h
  /-- Field (2). The alignment and the size of the seed. -/
  aligned : toBufferSlab.Aligned (1/2400) I₀
  /-- The cap input. Its size is the number `a`, at most `η₁` as part of the input. -/
  cap : CutoffInput p
  cap_size : cap.d.η.toReal ≤ P.seed.threshold
  metric₀ : ∀ x, coefMatrix (slab.slice (0,x)) = cap.h x
  second₀ : ∀ x, coefMatrix (slab.k (0,x)) = cap.l x
  seed₀ : ∀ (x : Space) (θ : Sphere),
    toBufferSlab.u (0,x,θ) = P.seed.U cap cap_size Frame.standard (x,θ)
  /-- Field (3). -/
  small : frame.Small η
  /-- Field (4). The threshold, the envelope, the estimates and the curvature bound. -/
  η_le : η ≤ P.ηE
  e : ℕ → ℝ
  exterior : toBufferSlab.ExteriorBounds P.par η e
  curvature : ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => PhaseSlab.size slab (t,x) (slab.riem (t,x))) 2 (sliceVolume slab t) ≤
      ENNReal.ofReal (P.par.K*η)
  /-- Field (5). The rough set, empty when there is none. -/
  rough : Set (ℝ × Space) := ∅
  rough_sub : rough ⊆ Icc 0 S ×ˢ Metric.closedBall 0 P.R

end Curvature.Optical.Buffer
