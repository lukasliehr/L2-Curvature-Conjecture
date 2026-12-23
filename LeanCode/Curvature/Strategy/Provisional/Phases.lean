import Curvature.Strategy.Provisional.Cut
import Curvature.Strategy.Provisional.Slope
import Curvature.Optical.NormalRays.Momentum.Regular
import Curvature.Optical.RayVariation.Construction
import Curvature.ProductSlab.Faces

/-!
# Signed phases and their curvature flux on a framed product

For `st:fm152-1:provisional-data`. A jointly smooth pair with nonzero slice gradient and
`Tu_σ = -σ|∇u_σ|` consists of signed phases of the product at every angle. The flux through the
level `u_σ = c` over `[r,S]` is the `L²(n dt dA_t)` norm of `R·L`, `L = T + σ∇u_σ/|∇u_σ|`, in the
adapted frame, which is orthonormal for the observer metric.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open DivCurl (arrayNorm)
open Optical
open Optical.AngularGeometry.NormalSlab (slice_deriv)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Family Model Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

/-- A jointly smooth pair of signed phases on a framed product, up to the two caps. -/
structure PhasePair (B : Framed S) where
  u : Sign → Family
  smooth : ∀ σ, Slab.SmoothParam Model (Icc 0 S) (u σ)
  equation : ∀ σ, ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ,
    B.product.rate p (fun q => u σ (q.1,q.2,θ)) =
      -σ.val * B.product.length p (B.product.grad p fun q => u σ (q.1,q.2,θ))
  regular : ∀ σ, ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, fderiv ℝ (fun x => u σ (p.1,x,θ)) p.2 ≠ 0

namespace PhasePair

variable {B : Framed S} (Q : PhasePair B) (σ : Sign) (θ : Sphere) {z : ChartPoint}

/-- The pair on a vacuum maximal product is a transported datum. -/
def transported (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal) :
    Dispersive.Rays.TransportedDatum S where
  pos := B.length
  le_one := hS
  slab := B.product
  vacuum := B.product_vacuum hv
  maximal := B.product_maximal hm
  u := Q.u
  smooth := Q.smooth
  equation := Q.equation
  regular := Q.regular

/-- The phase at a fixed angle. -/
def phase (z : ChartPoint) : ℝ := Q.u σ (z.1,z.2,θ)

/-- The slice gradient, its length, and the unit vector `σ∇u/|∇u|`. -/
def grad (z : ChartPoint) : ChartSpace := B.product.grad z (Q.phase σ θ)
def slope (z : ChartPoint) : ℝ := B.product.length z (Q.grad σ θ z)
def N (z : ChartPoint) : ChartSpace := (σ.val / Q.slope σ θ z) • Q.grad σ θ z

/-- The null generator `L = T + σ∇u/|∇u|`. -/
def L (z : ChartPoint) : ChartPoint := B.T z + (0,Q.N σ θ z)

theorem phase_slab : Slab.Smooth (Icc 0 S) (Q.phase σ θ) := NormalData.fixed_angle (Q.smooth σ) θ

theorem phase_smooth : ContDiffOn ℝ ∞ (Q.phase σ θ) (slab S) := fun z hz =>
  (Q.phase_slab σ θ z hz).regular hz

theorem phase_diff (hz : z ∈ slab S) : DifferentiableWithinAt ℝ (Q.phase σ θ) (slab S) z :=
  (Q.phase_smooth σ θ).differentiableOn (by simp) z hz

theorem rate_eq (hz : z ∈ slab S) :
    B.product.rate z (Q.phase σ θ) = -σ.val * Q.slope σ θ z := Q.equation σ z hz.1 θ

theorem grad_ne (hz : z ∈ slab S) : Q.grad σ θ z ≠ 0 := fun h => by
  refine Q.regular σ z hz.1 θ (ContinuousLinearMap.ext fun v => ?_)
  have hd := space_pair B hz (Q.phase_diff σ θ hz) v
  change B.g z (Q.grad σ θ z) v = _ at hd
  rw [h,map_zero] at hd
  have hf := slice_deriv (J := B.times) hz.1 (Q.phase_diff σ θ hz)
  exact (DFunLike.congr_fun hf.fderiv v).trans hd.symm

theorem slope_pos (hz : z ∈ slab S) : 0 < Q.slope σ θ z :=
  Real.sqrt_pos.mpr (B.positive hz _ (Q.grad_ne σ θ hz))

/-- The generator is null and future directed, with `𝐠(L,T) = -1`. -/
theorem L_null (hz : z ∈ slab S) : B.metric z (Q.L σ θ z) (Q.L σ θ z) = 0 ∧
    B.metric z (B.T z) (Q.L σ θ z) = -1 := by
  have hn := (B.n_pos hz).ne'
  have hs := Q.slope_pos σ θ hz
  have hg : B.g z (Q.grad σ θ z) (Q.grad σ θ z) = Q.slope σ θ z ^ 2 :=
    (Real.sq_sqrt (B.nonneg hz _)).symm
  have hN : B.g z (Q.N σ θ z) (Q.N σ θ z) = 1 := by
    rw [N,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hg]
    have h := Dispersive.Rays.TransportedDatum.sign_sq σ
    field_simp
    linear_combination h
  constructor
  · rw [B.metric_apply]
    simp only [L,Lapse.Fields.T,Prod.fst_add,Prod.snd_add,add_zero,zero_add,hN]
    field_simp
    norm_num
  · rw [B.normal]
    simp only [L,Lapse.Fields.T,Prod.fst_add,add_zero]
    field_simp

/-- At every angle the phase is a signed phase of the product. -/
theorem signed : Coarea.SignedPhase (V := Space) A B.field B.times (cutClock B.times)
    (fun _ => Space) slice σ.val (Q.phase σ θ ∘ incl) where
  toTemporalSlab := B.slabMetric.temporal
  smooth_t := cut_clock
  smooth_u := smooth_scalar (Q.phase_slab σ θ)
  sign := σ.property
  slope_pos q := by
    rw [slope_length (Q.phase_diff σ θ (incl_mem_slab q))]
    exact Q.slope_pos σ θ (incl_mem_slab q)
  signed q := by
    rw [normal_rate (Q.phase_diff σ θ (incl_mem_slab q)),
      slope_length (Q.phase_diff σ θ (incl_mem_slab q))]
    exact Q.rate_eq σ θ (incl_mem_slab q)

/-- The generator of the levels is `L`. -/
theorem signed_L (q : B.times × Space) : dι q ((Q.signed σ θ).null.L q) = Q.L σ θ (incl q) := by
  have hd := Q.phase_diff σ θ (incl_mem_slab q)
  rw [(Q.signed σ θ).null_L,map_add,map_smul,slice_gradient hd,slope_length hd,
    B.slabMetric.normal_eq]
  exact congrArg (B.T (incl q) + ·) (Prod.ext (mul_zero _) rfl)

/-- The curvature contracted with the generator in the adapted frame. -/
def RL (z : ChartPoint) (a : Fin 4 × Fin 4 × Fin 4) : ℝ :=
  B.four z (B.e a.1 z) (B.e a.2.1 z) (B.e a.2.2 z) (Q.L σ θ z)

/-- The measure `n dt dA_t` of the level `u_σ(·,θ) = c`. -/
def face (c : ℝ) : Measure (B.times × Space) := (Q.signed σ θ).face c

/-- The flux through the level `u_σ(·,θ) = c` over `[r,S]`. -/
def flux (c r : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun q => arrayNorm (Q.RL σ θ (incl q))) 2
    ((Q.face σ θ c).restrict {q | q.1.val ∈ Icc r S})

theorem time_set {J : Time.Domain} (r s : ℝ) :
    MeasurableSet {q : J × Space | q.1.val ∈ Icc r s} :=
  (measurable_subtype_coe.comp measurable_fst) measurableSet_Icc

/-- Integration over a face is integration of `n dA_t` over the sections and then in time. -/
theorem lintegral_face (c : ℝ) {F : B.times × Space → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂Q.face σ θ c) = ∫⁻ t in Icc 0 S,
      ∫⁻ q, F q * ENNReal.ofReal (B.n (incl q)) ∂(Q.signed σ θ).sectionArea t c := by
  refine ((Q.signed σ θ).lintegral_face c hF).trans ?_
  simp only [B.slabMetric.lapse_eq]
  rfl

/-- An empty face has flux zero. -/
theorem flux_empty (c r : ℝ) (h : ∀ z ∈ slab S, z.1 ∈ Icc r S → Q.phase σ θ z ≠ c) :
    Q.flux σ θ c r = 0 := by
  have hz : (Q.face σ θ c).restrict {q | q.1.val ∈ Icc r S} = 0 := by
    refine Measure.restrict_eq_zero.mpr (measure_mono_null (fun q hq => ?_)
      (ae_iff.mp ((Q.signed σ θ).face_level c)))
    exact h (incl q) (incl_mem_slab q) hq
  rw [flux,hz,eLpNorm_measure_zero]

end PhasePair
end Curvature.Strategy.Provisional
