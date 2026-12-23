import Curvature.Strategy.Provisional.FluxCut
import Curvature.Strategy.Provisional.Preparation

/-!
# Provisional geometry in the selected normal labels

Definition 152.2, `st:fm152-1:provisional-data`. A smooth vacuum maximal normal product on
`[0,S] × ℝ³` with an adapted Coulomb frame, two signed phases and the bounds (B1)-(B4), whose
initial data are the physical cap and the seed of a cap input. The norms are the extended mixed
norms of the framed product. All bounds persist on shorter prefixes.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign plus minus)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open RicciCoordinates (form)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The sizes `0 < ε ≤ 1 ≤ M` with `Mε ≤ η ≤ 1`. -/
structure Sizes where
  ε : ℝ
  M : ℝ
  η : ℝ
  range : ε ∈ Ioc (0:ℝ) 1
  one_le : 1 ≤ M
  small : M * ε ≤ η
  unit : η ≤ 1

namespace Sizes
variable (z : Sizes)

/-- The size `m = Mε` of the provisional bounds. -/
def m : ℝ := z.M * z.ε

/-- The size `β = M²ε`. -/
def β : ℝ := z.M ^ 2 * z.ε

theorem m_le : z.m ≤ z.η := z.small

theorem m_mem : z.m ∈ Ioc (0:ℝ) 1 :=
  ⟨mul_pos (zero_lt_one.trans_le z.one_le) z.range.1,z.small.trans z.unit⟩

theorem η_mem : z.η ∈ Ioc (0:ℝ) 1 := ⟨z.m_mem.1.trans_le z.small,z.unit⟩

theorem β_eq : z.β = z.M * z.m := by rw [β,m]; ring

theorem m_le_β : z.m ≤ z.β := by
  rw [z.β_eq]
  exact le_mul_of_one_le_left z.m_mem.1.le z.one_le

theorem ε_le_m : z.ε ≤ z.m := le_mul_of_one_le_left z.range.1.le z.one_le

end Sizes

variable {S r d : ℝ}

/-- A smooth vacuum maximal normal product with lapse at most one, an adapted Coulomb frame and
two signed phases. The integral of `n|k|` along every normal line is at most `d`. -/
structure Geometry (S d : ℝ) extends Framed S where
  time : S ≤ 1
  lapse : ∀ z ∈ slab S, n z ≤ 1
  limit : ∀ t ∈ Icc 0 S, Tendsto (fun x => n (t,x)) (cocompact ChartSpace) (𝓝 1)
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal
  coulomb : toFramed.Coulomb
  nonneg : 0 ≤ d
  shear : toFramed.distortion ≤ ENNReal.ofReal d
  phases : PhasePair toFramed

theorem cut_leafK (B : Framed S) (hr : r ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 r) :
    (cut B hr).leafK t = B.leafK t := by
  refine congrArg Tensor.ofFormField (funext fun y => ?_)
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  exact ((cut B hr).product_k (t,y) u v).trans ((cut_k B hr ⟨ht,mem_univ _⟩ u v).trans
    (B.product_k (t,y) u v).symm)

theorem cut_distortion (B : Framed S) (hr : r ∈ Ioc 0 S) :
    (cut B hr).distortion ≤ B.distortion := by
  refine iSup_mono fun x => ?_
  refine le_trans (setLIntegral_mono' measurableSet_Icc fun t ht => le_of_eq ?_)
    (lintegral_mono_set (Icc_subset_Icc_right hr.2))
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hr.2⟩
  rw [(cut B hr).slabRate_eq ht,B.slabRate_eq ht',cut_leafK B hr ht]
  rfl

namespace Geometry
variable (G : Geometry S d)

/-- The connection setting of the product with its frame. -/
def connection : Connection.Setting A G.field (cutClock G.times) := Framed.setting G.maximal

/-- The clock gradient is `-n⁻¹T`, every level is a full slice with tangent space `ker dt`, and
the frame is a Coulomb frame of a vacuum maximal setting. -/
theorem foliation :
    (∀ q, dι q (gradient A G.field (cutClock G.times) q) = -(G.n (incl q))⁻¹ • G.T (incl q)) ∧
    (∀ r : G.times, range (slice r) = {q : G.times × Space | cutClock G.times q = r.val}) ∧
    (∀ (r : G.times) (x : Space) (v : TangentSpace A (slice r x)),
      mvfderiv A (cutClock G.times) (slice r x) v = 0 ↔
        ∃ w : TangentSpace 𝓘(ℝ,Space) x, mfderiv 𝓘(ℝ,Space) A (slice r) x w = v) ∧
    G.connection.metric.Vacuum ∧ G.connection.Coulomb := by
  refine ⟨G.slabMetric.clock_gradient,fun r => ?_,fun r x v => ?_,
    Framed.setting_vacuum (hm := G.maximal) G.vacuum,
    (Framed.setting_coulomb (hm := G.maximal)).mpr G.coulomb⟩
  · ext q
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · exact fun h => ⟨q.2,Prod.ext (Subtype.ext h.symm) rfl⟩
  · rw [ProductSlab.clock_deriv]
    constructor
    · intro h
      refine ⟨(dι (slice r x) v).2,(incl_invertible (slice r x)).injective ?_⟩
      exact (Optical.NormalizedPhase.Interval.slice_deriv r x _).trans (Prod.ext h.symm rfl)
    · rintro ⟨w,rfl⟩
      exact congrArg Prod.fst (Optical.NormalizedPhase.Interval.slice_deriv r x w)

/-- The two phases on the product as a transported datum. -/
def transported : Dispersive.Rays.TransportedDatum S :=
  G.phases.transported G.time G.vacuum G.maximal

/-- The product with its frame and phases as a labelled product slab. -/
def labelled : ProductSlab.Data S where
  pos := G.length
  le_one := G.time
  G := G.field
  frame := G.connection
  product := G.field_form
  vacuum := G.foliation.2.2.2.1
  coulomb := G.foliation.2.2.2.2
  u σ θ := G.phases.phase σ θ ∘ incl
  smooth_u σ θ := (G.phases.signed σ θ).smooth_u
  slope_pos σ θ := (G.phases.signed σ θ).slope_pos
  signed σ θ := (G.phases.signed σ θ).signed

/-- A larger distortion bound. -/
def weaken (G : Geometry S d) {e : ℝ} (h : d ≤ e) : Geometry S e :=
  {G with nonneg := G.nonneg.trans h, shear := G.shear.trans (ENNReal.ofReal_le_ofReal h)}

/-- The geometry on a shorter positive prefix. -/
def restrict (hr : r ∈ Ioc 0 S) : Geometry r d where
  toFramed := cut G.toFramed hr
  time := hr.2.trans G.time
  lapse z hz := G.lapse z (slab_subset hr.2 hz)
  limit t ht := G.limit t ⟨ht.1,ht.2.trans hr.2⟩
  vacuum := cut_vacuum _ hr G.vacuum
  maximal := cut_maximal _ hr G.maximal
  coulomb := cut_coulomb _ hr G.coulomb
  nonneg := G.nonneg
  shear := (cut_distortion _ hr).trans G.shear
  phases := G.phases.cut hr

end Geometry
end Curvature.Strategy.Provisional
