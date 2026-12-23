import Curvature.ProductSlab.WaveTransfer.Atoms

/-!
# Short-interval data from core operators and band bounds

Proposition `st:x3-161:short-instantiation`. The completed operators of the core data, a scalar
Sobolev constant at the caps, a bound of the lapse gradient, and the band and slice bounds on the
original product give the prefix data for short-interval signed atoms, if the smallness conditions
`C_U²C_I'α ≤ 1/2` and `2√2C_UC_I'(1+C_SN)α√S ≤ 1/2` hold.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Impulse (ShortChart ShortData)
open Restart.Completed (HomOne)
open Strichartz.FixedFace (WaveData)

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} {h : WaveData D Λ K ε M η} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

/-- The geometry of the short data from fixed-face data and a bound N of `‖dn‖_{L^∞L³(dμ)}`. -/
theorem chartOf (h : WaveData D Λ K ε M η) {N : ℝ} (h₀ : 0 ≤ N)
    (hN : h.chart.cut.whole.slope ≤ ENNReal.ofReal N) : ShortChart D Λ K ε M η N :=
  ⟨h.chart,h.weight_pos,h.joint,h₀,hN⟩

namespace CoreData

/-- The short-interval data with the completed operators of the core data. -/
def short (P : CoreData h X) {C_S N Kb : ℝ} (H : ShortChart D Λ K ε M η N)
    (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) (hC : 0 ≤ C_S)
    (hS : ∀ t ∈ Icc 0 S, ∀ w : HomOne,
      valueSize (D.leaf t) w ≤ ENNReal.ofReal C_S * gradientSize (D.leaf t) w)
    (hsmall : 2 * √2 * cauchyConstant K * P.C_I * (1 + C_S * N) * P.α * √S ≤ 1 / 2)
    {ψ : FixedPhase.Partition} {A : Wave.Point 3 → FixedPhase.Entries}
    (hA : H.slab.product.Connection A) (hE : H.slab.product.Estimates ψ A Kb) :
    ShortData H C_S Kb X where
  impulse := P.impulse H hs
  cap_eq t y := h.chart.cap_eq h.weight_pos t y
  src_eq F := h.chart.srcNorm_eq F
  sobolev_nonneg := hC
  sobolev := hS
  small := by
    have e : (P.impulse H hs).C_R * η = P.α := div_mul_cancel₀ _ h.weight_pos.ne'
    rw [e]
    exact hsmall
  atoms := P.atoms H hA hE
  convention := rfl
  spectral_eq _ := rfl
  realizes := P.atoms_realizes H hA hE

/-- **Proposition** `st:x3-161:short-instantiation`. Let P be core data with `C_U²C_I'α ≤ 1/2`, let
`C_S, N ≥ 0` with `‖w‖_{6,t} ≤ C_S‖dw‖_{2,t}` for every w in `Ḣ¹` at each cap and
`‖dn‖_{L^∞L³(dμ)} ≤ N`, and let `2√2C_UC_I'(1+C_SN)α√S ≤ 1/2`. Let the original product with its
signed phases have the band bounds for a partition ψ and the slice bounds for the connection array A
and compact smooth functions, all with the constant `K_band`. Then there are short-interval data
with these phases, frame and constants on X. They use the complex atom convention, the given
partition and connection array, and the completed operators of the impulse data of P. -/
theorem short_instantiation (P : CoreData h X) {C_S N Kb : ℝ}
    (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) (hC : 0 ≤ C_S) (h₀ : 0 ≤ N)
    (hS : ∀ t ∈ Icc 0 S, ∀ w : HomOne,
      valueSize (D.leaf t) w ≤ ENNReal.ofReal C_S * gradientSize (D.leaf t) w)
    (hN : h.chart.cut.whole.slope ≤ ENNReal.ofReal N)
    (hsmall : 2 * √2 * cauchyConstant K * P.C_I * (1 + C_S * N) * P.α * √S ≤ 1 / 2)
    {ψ : FixedPhase.Partition} {A : Wave.Point 3 → FixedPhase.Entries}
    (hA : (chartOf h h₀ hN).slab.product.Connection A)
    (hE : (chartOf h h₀ hN).slab.product.Estimates ψ A Kb) :
    ∃ Q : ShortData (chartOf h h₀ hN) C_S Kb X, Q.impulse = P.impulse (chartOf h h₀ hN) hs ∧
      Q.atoms.ψ = ψ ∧ Q.atoms.A = A ∧ Q.atoms.R = .complex ∧ Q.impulse.C_U = cauchyConstant K ∧
      Q.impulse.C_I = P.C_I ∧ Q.alpha = P.α ∧ (∀ k : X, Q.impulse.path k = P.path k) ∧
      ∀ k : X, Q.impulse.source k = P.R k :=
  ⟨P.short (chartOf h h₀ hN) hs hC hS hsmall hA hE,rfl,rfl,rfl,rfl,rfl,rfl,
    div_mul_cancel₀ _ h.weight_pos.ne',fun _ => rfl,fun _ => rfl⟩

end CoreData
end Curvature.ProductSlab
