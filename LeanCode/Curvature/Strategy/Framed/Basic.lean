import Curvature.Connection.Classes.TemporalBound
import Curvature.Optical.Lapse.Leaf.Regular
import Curvature.Strategy.Arrays

/-!
# Framed normal products with low connection bounds

Definitions `st:fm039-2:graph-connection-bounds` and `st:fm154-4:normal-data`. The metric
`-n² dt² + g(t)` on `[0,s] × ℝ³` and its adapted frame are smooth up to both time faces. The
connection arrays consist of the lowered entries with `α < β`, and all norms are extended norms
over the leaves with the geometric volume. Essential suprema in time use Lebesgue measure.
-/

open Module Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace ChartSmooth)
open Connection (lower lower_sq sign)
open Strategy (Pair)

variable {s : ℝ} {ι : Type*}

namespace Fields

variable (B : Fields s)

/-- The lowered connection entry `(A_μ)_{αβ} = 𝐠(𝐃_{e_μ} e_β,e_α)`. -/
def conn (μ α β : Fin 4) (z : ChartPoint) : ℝ := lower (B.A μ z) α β

/-- The array of the spatial connection `A = (A₁,A₂,A₃)`. -/
def pairs (a : Fin 3 × Pair) : ChartPoint → ℝ := B.conn a.1.succ a.2.val.1 a.2.val.2

/-- The array of the temporal connection `A₀`. -/
def pairs₀ (a : Pair) : ChartPoint → ℝ := B.conn 0 a.val.1 a.val.2

/-- All four frame derivatives of a family. -/
def full (U : ι → ChartPoint → ℝ) (a : Fin 4 × ι) (z : ChartPoint) : ℝ :=
  fderivWithin ℝ (U a.2) (slab s) z (B.e a.1 z)

/-- The Coulomb condition `∑ᵢ (∇_{eᵢ}A)_{eᵢ} = 0` for the spatial entries, written in the frame. -/
def Coulomb : Prop := ∀ z ∈ slab s, ∀ j l : Fin 3,
  ∑ i : Fin 3, fderivWithin ℝ (B.conn i.succ j.succ l.succ) (slab s) z (B.e i.succ z) -
    ∑ i : Fin 3, ∑ m : Fin 3, B.conn i.succ m.succ i.succ z * B.conn m.succ j.succ l.succ z = 0

end Fields

/-- **Definition** `st:fm039-2:graph-connection-bounds`. The connection bounds of size m on a
normal product with an adapted frame. -/
structure Framed.ConnectionBounds (B : Framed s) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  spatial : B.mixed ⊤ 2 B.pairs + B.mixed ⊤ 2 (B.full B.pairs) ≤ ENNReal.ofReal m
  temporal : B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) ≤ ENNReal.ofReal m

/-- **Definition** `st:fm154-4:normal-data`. A framed normal product over `[0,s]` of size m: a
maximal vacuum with a Coulomb frame, whose curvature and connection satisfy the low bounds. -/
structure NormalData (s m : ℝ) extends Framed s where
  time : s ≤ 1
  size : 0 < m
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal
  coulomb : toFramed.Coulomb
  curvature : toFramed.mixed ⊤ 2 toFramed.R ≤ ENNReal.ofReal m
  spatial : toFramed.mixed ⊤ 2 toFramed.pairs + toFramed.mixed ⊤ 2 (toFramed.d toFramed.pairs) ≤
    ENNReal.ofReal m
  temporal : toFramed.mixed ⊤ 4 toFramed.pairs₀ +
    toFramed.mixed ⊤ 2 (toFramed.d toFramed.pairs₀) ≤ ENNReal.ofReal m

namespace Framed

variable (B : Framed s) {z : ChartPoint}

/-- The lowered entries are pairings with the frame. -/
theorem conn_eq (hz : z ∈ slab s) (μ α β : Fin 4) :
    B.conn μ α β z = B.metric z (B.derivative (B.e β) z (B.e μ z)) (B.e α z) := by
  change sign α * B.Aform z (B.e μ z) α β = _
  rw [B.Aform_eq hz,← mul_assoc,Connection.sign_mul,one_mul]

/-- The connection is skew in the lowered pair. -/
theorem conn_skew (hz : z ∈ slab s) (μ α β : Fin 4) : B.conn μ α β z = -B.conn μ β α z :=
  B.Aform_skew hz _ α β

theorem conn_diag (hz : z ∈ slab s) (μ α : Fin 4) : B.conn μ α α z = 0 := by
  have h := B.conn_skew hz μ α α
  linarith

theorem conn_smooth (μ α β : Fin 4) : ContDiffOn ℝ ∞ (B.conn μ α β) (slab s) :=
  contDiffOn_const.mul (B.A_smooth μ α β)

theorem pairs_smooth (a : Fin 3 × Pair) : ContDiffOn ℝ ∞ (B.pairs a) (slab s) :=
  B.conn_smooth _ _ _

theorem pairs₀_smooth (a : Pair) : ContDiffOn ℝ ∞ (B.pairs₀ a) (slab s) := B.conn_smooth _ _ _

theorem full_smooth {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s))
    (a : Fin 4 × ι) : ContDiffOn ℝ ∞ (B.full U a) (slab s) :=
  ((hU a.2).fderivWithin B.unique (by simp)).clm_apply (B.e_smooth _)

end Framed
end Curvature.Optical.Lapse
