import Curvature.ProductSlab.Sources.Reference
import Curvature.Recovery.ArrayDual.Measures
import Curvature.Strategy.Framed.Estimates.Critical

/-!
# Product norms and low forcing data

Definition `st:fd171-2:data`. A normal datum of size `m ≤ 1` with `Λ⁻¹ ≤ g ≤ Λ`, `1/2 ≤ n ≤ 1` and
the low bounds of the temporal connection, the lapse and the acceleration `a = d log n`. The arrays
`A` and `A₀` consist of the independent entries, `da = (e_i(a_j))` is `D.d (D.ds log n)`, the
components of `∇a` are the entries of the leaf Hessian of `log n`, and `Ta = (T(a_i))` is
`D.rateArray`. All mixed norms are extended norms with essential suprema, and the separate supremum
of `|dn|` includes the caps. The norms for `dV = n dt dμ_t` and for the scalar dual are
`Fields.bulk`, `Fields.scalarDual` and `Fields.mixedDual`, and the leaf constant
`C_S = (4/√3) Λ^(3/2)` is `GlobalChart.sobolevFactor Λ`. They are defined on every normal product.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Framed (len)
open ReferenceLapse (ambientLength)

variable {Λ L S m t : ℝ}

/-- The norm `‖𝐃k‖` in `L^∞_t L^2`, where `k` is extended by zero in each normal slot and the
length is the one of the observer metric. -/
def Framed.ambientSize {s : ℝ} (B : Framed s) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (fun x : ChartSpace => ambientLength B.product (t,x)) 2 (B.leaf t)) ⊤
    (volume.restrict (Icc 0 s))

/-- **Definition** `st:fd171-2:data`. The low forcing data at `(Λ,L)` of size `m` over `[0,S]`. -/
structure LowForcingData (Λ L S m : ℝ) extends NormalData S m where
  one_le_Λ : 1 ≤ Λ
  one_le_L : 1 ≤ L
  small : m ≤ 1
  comparison : ∀ z ∈ slab S, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ g z v v ∧ g z v v ≤ Λ * ‖v‖^2
  lapse : ∀ z ∈ slab S, n z ∈ Icc (1/2:ℝ) 1
  rate : toNormalData.mixed ⊤ 2 (toNormalData.dt toNormalData.pairs) ≤ ENNReal.ofReal m
  temporal_low : toNormalData.mixed ⊤ 3 (toNormalData.d toNormalData.pairs₀) +
    toNormalData.mixed ⊤ (3/2) (toNormalData.d (toNormalData.d toNormalData.pairs₀)) +
    toNormalData.mixed 2 ⊤ toNormalData.pairs₀ +
    toNormalData.mixed 2 (42/13) (toNormalData.dt toNormalData.pairs₀) +
    toNormalData.mixed 2 (14/9) (toNormalData.d (toNormalData.dt toNormalData.pairs₀)) ≤
      ENNReal.ofReal m
  acceleration_low : toNormalData.mixed ⊤ 2 (toNormalData.ds n) +
    (⨆ z ∈ slab S, ENNReal.ofReal (len (toNormalData.ds n) z)) +
    toNormalData.mixed ⊤ 2 (toNormalData.hessArray fun z => Real.log (n z)) +
    toNormalData.mixed ⊤ 3 (toNormalData.hessArray fun z => Real.log (n z)) +
    toNormalData.mixed ⊤ 2 toNormalData.rateArray + toNormalData.mixed ⊤ 3 toNormalData.rateArray +
    toNormalData.ambientSize ≤ ENNReal.ofReal (L*m)

namespace LowForcingData

variable (D : LowForcingData Λ L S m)

/-- The two pointwise comparisons on the product. -/
theorem compared : D.toFields.Comparison Λ where
  toMetricFamily := D.toFramed.metricFamily
  one := D.one_le_Λ
  smooth_n := D.smooth_n
  comparison := D.comparison
  lapse := D.lapse

include D in
theorem scale_nonneg : 0 ≤ L*m := mul_nonneg (zero_le_one.trans D.one_le_L) D.size.le

/-- The single bounds of the temporal connection. -/
structure TemporalBounds : Prop where
  d_three : D.mixed ⊤ 3 (D.d D.pairs₀) ≤ ENNReal.ofReal m
  dd : D.mixed ⊤ (3/2) (D.d (D.d D.pairs₀)) ≤ ENNReal.ofReal m
  sup : D.mixed 2 ⊤ D.pairs₀ ≤ ENNReal.ofReal m
  rate : D.mixed 2 (42/13) (D.dt D.pairs₀) ≤ ENNReal.ofReal m
  d_rate : D.mixed 2 (14/9) (D.d (D.dt D.pairs₀)) ≤ ENNReal.ofReal m
  four : D.mixed ⊤ 4 D.pairs₀ ≤ ENNReal.ofReal m
  d_two : D.mixed ⊤ 2 (D.d D.pairs₀) ≤ ENNReal.ofReal m

theorem temporal_bounds : D.TemporalBounds := by
  obtain ⟨h,h₅⟩ := split_le D.temporal_low
  obtain ⟨h,h₄⟩ := split_le h
  obtain ⟨h,h₃⟩ := split_le h
  obtain ⟨h₁,h₂⟩ := split_le h
  exact ⟨h₁,h₂,h₃,h₄,h₅,(split_le D.temporal).1,(split_le D.temporal).2⟩

/-- The single bounds of the lapse and the acceleration. -/
structure LapseBounds : Prop where
  gradient : D.mixed ⊤ 2 (D.ds D.n) ≤ ENNReal.ofReal (L*m)
  sup : ∀ z ∈ slab S, len (D.ds D.n) z ≤ L*m
  hessian_two : D.mixed ⊤ 2 (D.hessArray fun z => Real.log (D.n z)) ≤ ENNReal.ofReal (L*m)
  hessian_three : D.mixed ⊤ 3 (D.hessArray fun z => Real.log (D.n z)) ≤ ENNReal.ofReal (L*m)
  rate_two : D.mixed ⊤ 2 D.rateArray ≤ ENNReal.ofReal (L*m)
  rate_three : D.mixed ⊤ 3 D.rateArray ≤ ENNReal.ofReal (L*m)
  ambient : D.ambientSize ≤ ENNReal.ofReal (L*m)

theorem lapse_bounds : D.LapseBounds := by
  obtain ⟨h,h₇⟩ := split_le D.acceleration_low
  obtain ⟨h,h₆⟩ := split_le h
  obtain ⟨h,h₅⟩ := split_le h
  obtain ⟨h,h₄⟩ := split_le h
  obtain ⟨h,h₃⟩ := split_le h
  obtain ⟨h₁,h₂⟩ := split_le h
  exact ⟨h₁,fun z hz => (ENNReal.ofReal_le_ofReal_iff D.scale_nonneg).mp
    ((le_iSup₂ (f := fun z (_ : z ∈ slab S) => ENNReal.ofReal (len (D.ds D.n) z)) z hz).trans h₂),
    h₃,h₄,h₅,h₆,h₇⟩

end LowForcingData

end Curvature.Optical.Lapse
