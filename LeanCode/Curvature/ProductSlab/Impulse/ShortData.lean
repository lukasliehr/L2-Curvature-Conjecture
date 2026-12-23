import Curvature.ProductSlab.Atoms.Budget
import Curvature.ProductSlab.Impulse.ChartSlab

/-!
# Prefix data for short-interval signed atoms

Definition `st:fm161-2:short-data`. `ShortChart` is the common chart on `[0,S]` with positive weight
`η`, jointly smooth phases and the bound N for `‖dn‖_{L^∞L³(dμ)}`. Its slab carries the graph
impulse data and the fixed-phase atom data of `ShortData`, so all of them use the same product,
frame, foliation and phases. The cap norm is `‖∇²v‖₂ + ‖dw‖₂ + η‖dv‖₂` and the source norm is
`‖dF‖_{L²(dV)}`.
-/

open Filter MeasureTheory Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab.Impulse

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval (incl)
open Restart.Completed (Graph HomOne leafVolume sizeTwo sizeZ)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

/-- The geometry of the short data. The normal product D with its frame and phases has a common
chart on `[0,S]` with the constants `Λ, K, ε, M` and the weight `η > 0`. The phases are jointly
smooth in all variables and `‖dn‖_{L^∞L³(dμ)} ≤ N`. -/
structure ShortChart (D : ProductSlab.Data S) (Λ K ε M η N : ℝ) : Prop where
  chart : CommonChart D D.full Λ K ε M η
  pos : 0 < η
  joint : ∀ σ, SmoothScalar ((A).prod (𝓡 2)) fun q : (D.J × Space) × Sphere => D.u σ q.2 q.1
  nonneg : 0 ≤ N
  lapse : chart.cut.whole.slope ≤ ENNReal.ofReal N

namespace ShortChart

variable {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} (h : ShortChart D Λ K ε M η N)

/-- The slab of the chart, with the lapse, slice metrics, frame and phases of D. -/
def slab : Slab S Λ := D.impulseSlab h.chart.cut h.joint (h.lapse.trans_lt ENNReal.ofReal_lt_top)

include h in
/-- The graph weight is `η`. -/
theorem weight : (chartWeight η : ℝ) = η := h.chart.weight_eq.1 h.pos

theorem slab_leaf (p : Point 3) : h.slab.leaf p = D.leaf p.1 p.2 := h.chart.cut.whole_leaf p

/-- The lapse, the metrics, the frame and the phases of the slab are the ones of the product. -/
theorem slab_eq (q : D.full.J × Space) : h.slab.n (incl q) = D.n D.full q ∧
    h.slab.leaf (incl q) = D.form D.full q.1 q.2 ∧
    (∀ i, h.slab.e i (incl q) = D.leg D.full i q) ∧
    ∀ σ θ, h.slab.u σ θ (incl q) = D.phi D.full σ θ q :=
  ⟨D.lapseAt_eq D.full q,
    (h.slab_leaf (incl q)).trans (congrFun (D.leaf_eq D.full q.1) q.2),
    fun i => D.legAt_apply i (z := incl q) q.1.2,fun σ θ => D.phaseAt_incl σ θ q⟩

/-- The slice measures of the slab are the Riemannian volumes `dμ_t`. -/
theorem slab_slice (t : D.full.J) :
    leafVolume (fun x => h.slab.leaf (t.val,x)) = D.μ (D.time D.full t) := by
  rw [← D.volume_form D.full t,← D.leaf_eq D.full t]
  exact congrArg leafVolume (funext fun x => h.slab_leaf (t.val,x))

theorem slab_density (q : D.full.J × Space) :
    h.slab.ρ (incl q) = D.n D.full q * D.density D.full q := by
  have hd := h.chart.cut.density_normal q.1.2 q.2
  rw [D.density_form D.full,← D.leaf_eq D.full q.1]
  exact congrArg₂ (· * ·) (D.lapseAt_eq D.full q) hd

/-- The measure of the slab is `dV = n dt dμ_t`. -/
theorem slab_volume : MeasurePreserving (incl : D.full.J × Space → Point 3) (D.vol D.full)
    (h.slab.volumeOn (strip 0 S)) := by
  have hm := incl_measurable D.full
  refine ⟨hm.measurable,Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hm.measurable hE,D.vol_eq D.full,withDensity_apply _ (hm.measurable hE),
    Slab.volumeOn,withDensity_apply _ hE,← FixedPhase.Product.slab_measure]
  refine Eq.trans ?_ ((incl_preserving D.full).setLIntegral_comp_preimage_emb hm
    (fun p => ENNReal.ofReal (h.slab.ρ p)) E)
  exact setLIntegral_congr_fun (hm.measurable hE) fun q _ =>
    congrArg ENNReal.ofReal (h.slab_density q).symm

end ShortChart

/-- Definition `st:fm161-2:short-data`, the prefix data for short-interval signed atoms on the
geometry `h`, with the Sobolev constant `C_S` at the caps, the band constant `Kb` and the spectral
space X. The constants `C_U`, `C_I'`, `C_R` and the equivalence factor `M` of the cap norms are the
ones of the impulse data. -/
structure ShortData {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} (h : ShortChart D Λ K ε M η N)
    (C_S Kb : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] where
  impulse : Data h.slab (chartWeight η) X
  /-- The cap norm `‖∇²v‖₂ + ‖dw‖₂ + η‖dv‖₂` with geometric lengths and the measure `dμ_t`. -/
  cap_eq : ∀ (t : Icc (0:ℝ) S) (y : Graph (chartWeight η)), ENNReal.ofReal (impulse.cap t y) =
    sizeTwo (D.leaf t) y + ENNReal.ofReal η * sizeZ (D.leaf t) (Graph.position y)
  /-- The source norm `‖dF‖_{L²(dV)}` with `dV = n dt dμ_t`. -/
  src_eq : ∀ F : HomForcing 0 S, ENNReal.ofReal (impulse.src F) = D.homNorm D.full F
  sobolev_nonneg : 0 ≤ C_S
  sobolev : ∀ t ∈ Icc 0 S, ∀ g : HomOne,
    valueSize (D.leaf t) g ≤ ENNReal.ofReal C_S * gradientSize (D.leaf t) g
  /-- The smallness condition with `α = C_R η`. -/
  small : 2 * √2 * impulse.C_U * impulse.C_I * (1 + C_S * N) * (impulse.C_R * η) * √S ≤ 1 / 2
  /-- The atom data on the same product with the same phases and spectral space. -/
  atoms : FixedPhase.AtomData h.slab.product Kb X
  convention : atoms.R = .complex
  spectral_eq : ∀ k, atoms.spectral k = impulse.spectral k
  /-- The local derivative maps are the weak spatial derivatives of the position. -/
  realizes : ∀ k, atoms.Realizes (impulse.P k) k

namespace ShortData

variable {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N} {C_S Kb : ℝ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]
    (P : ShortData h C_S Kb X)

/-- The number `α = C_R η`. -/
def alpha : ℝ := P.impulse.C_R * η

theorem alpha_nonneg : 0 ≤ P.alpha := mul_nonneg P.impulse.C_R_nonneg h.pos.le

/-- The residual bound `‖dRk‖_{L²(dV)} ≤ α‖λk‖₂`. -/
theorem source_le (k : X) : P.impulse.src (P.impulse.source k) ≤
    P.alpha * (spectralWeight (P.impulse.spectral k)).toReal := by
  have h₁ := P.impulse.source_le k
  rwa [h.weight] at h₁

end ShortData
end Curvature.ProductSlab.Impulse
