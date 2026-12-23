import Curvature.Aggregation.SignedPrefix.Charts
import Curvature.Aggregation.SignedPrefix.Choices
import Curvature.Strategy.Selected.Signed
import Curvature.TransportCap.Physical

/-!
# Signed prefixes

Definition `st:zp-s136:signed-prefix`. A signed prefix consists of a sign `q`, a cap input at most
at the two thresholds, a smooth maximal vacuum normal product over `[0,S]` with its ordered pair of
phases, whose initial data are the normalized signed cap and the glued seed, one increasing branch
with its transported section charts, the bound `|b - 1| ≤ κ/2`, a size `0 < η ≤ κ = 1/64` and a cap
system at every dyadic frequency. The choices `C` are fixed before the prefix. The frequency, the
power, the macrocap and the spectral datum vary last. The record gives the transport slab and the
localizer of Definition `st:fm139-1:transport-data`, with the symbol `f = χ₀τβ^p`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical.AngularGeometry
open Optical.NormalData (Sign)
open Strategy.Provisional (CapValues)
open Strategy.Selected (signed signed_size)
open TransportCap (Compared Localizer Transport)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The size of the signed input is the size of the input. -/
theorem signed_threshold {I : CutoffInput p} {r : ℝ} (h : I.d.η.toReal ≤ r) (q : Sign) :
    (signed I q).d.η.toReal ≤ r := by rwa [signed_size]

/-- **Definition** `st:zp-s136:signed-prefix`. The input `cap` is unsigned and the cap and the seed
use `(g_in,qk_in)`. The slab with its two phases, `0 < S ≤ 1`, the vacuum equation and maximality
are the fields of `datum`, whose fields have smooth local extensions at both time faces. The charts
belong to the chosen branch, `u₋` for the minus sign and `-u₊(t,x,-ω)` for the plus sign. -/
structure SignedPrefix (C : PrefixChoices p) (S η : ℝ) where
  q : Sign
  cap : CutoffInput p
  threshold : cap.d.η.toReal ≤ C.preparation.threshold
  datum : TransportedDatum S
  lapse : ∀ t ∈ Icc 0 S, ∀ x, datum.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1
  initial : CapValues C.preparation (signed cap q) (signed_threshold threshold q) datum
  compared : Compared datum.slab C.K
  branch : Sign
  charts : TransportedCharts (increasing datum branch) C.K
  near : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ,
    |(increasing datum branch).b x θ - 1| ≤ 1 / 64 / 2
  size : η ∈ Ioc (0:ℝ) (1/64)
  system : ∀ j, CapSystem C.caps j

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The increasing phase of the prefix. -/
abbrev phase : SpherePhase X.datum.slab := increasing X.datum X.branch

/-- The slab, the phase and the charts of the prefix as a transport slab. The bound of `b` follows
from `|b - 1| ≤ κ/2`. -/
def transport : Transport S C.K where
  pos := X.datum.pos
  slab := X.datum.slab
  phase := X.phase
  height_le := X.datum.le_one
  one_le := C.one_le_K
  maximal := X.datum.maximal
  vacuum := X.datum.vacuum
  n_mem := fun x hx => X.lapse x.1 hx x.2
  b_mem := fun x hx θ => by
    have h := abs_le.mp (X.near x hx θ)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  compared := X.compared
  chart := X.charts.chart

/-- The output cutoff and the size as a localizer of the transport data. -/
def localizer : Localizer C.slope where
  ε := η
  pos := X.size.1
  le := X.size.2
  one_le := C.one_le_slope
  χ₀ := C.χ₀
  smooth := C.smooth
  range := C.range
  slope := C.slope_le

/-- The null lapse `b = |d_xu|⁻¹`. -/
def b (x : ℝ × Space) (θ : Sphere) : ℝ := X.phase.b x θ

/-- The expansion `τ = tr_P DL`. -/
def tau (x : ℝ × Space) (θ : Sphere) : ℝ := Optical.PhaseSlab.tau X.phase x θ

/-- The unit normal `N = -b∇u` of the sections. -/
def N (x : ℝ × Space) (θ : Sphere) : Space := Optical.PhaseSlab.normal X.phase x θ

/-- The null generator `L = T + N`. -/
def L (x : ℝ × Space) (θ : Sphere) : ℝ × Space := X.phase.L x θ

/-- The symbol `f = χ₀τβ^r` with `β = b - 1` and `β⁰ = 1`. -/
def f (r : ℕ) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  C.χ₀ x.2 * X.tau x θ * (X.b x θ - 1) ^ r

/-- The amplitude `af` with `a = b⁻¹`. -/
def amplitude (r : ℕ) (x : ℝ × Space) (θ : Sphere) : ℝ := (X.b x θ)⁻¹ * X.f r x θ

/-- The scale `e = ηκ^r`. -/
def e (_ : SignedPrefix C S η) (r : ℕ) : ℝ := η * (1/64) ^ r

theorem e_pos (r : ℕ) : 0 < X.e r := mul_pos X.size.1 (by positivity)

/-- The transport slab has the fields and the symbol of the prefix. -/
theorem transport_fields (r : ℕ) (x : ℝ × Space) (θ : Sphere) :
    X.transport.b x θ = X.b x θ ∧ X.transport.tau x θ = X.tau x θ ∧
      X.transport.N x θ = X.N x θ ∧ X.transport.L x θ = X.L x θ ∧
      X.transport.symbol X.localizer r x θ = X.f r x θ := ⟨rfl,rfl,rfl,rfl,rfl⟩

end SignedPrefix

end Curvature.Aggregation
