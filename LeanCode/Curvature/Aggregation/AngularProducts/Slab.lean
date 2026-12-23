import Curvature.Aggregation.CapInputs.NormalPair
import Curvature.Aggregation.Single.Field

/-!
# The slab of a signed prefix as data of the cap records

Definition `st:angular:products`. The normal product, the increasing phase and the transported
charts of a prefix are the common data of all cap records of the prefix. The comparison constant of
a transport record is free, so that it can be chosen among the numbers which precede the prefix. The
symbols `f = χ₀τ(b-1)^p` vanish together with all derivatives off a closed interval of physical
labels. The orthonormal frame of the slices is obtained by the process of Gram and Schmidt from the
coordinate vectors of the normal labels, so it does not depend on the angles.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open CapInputs (ChartedSlab LabelCharts SymbolData)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open Optical.Slab (side)
open TransportCap (Compared Localizer Plane SliceFrame Transport)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The product, the phase and the transported charts of the prefix, as data of the cap records. -/
def charted : ChartedSlab S C.K where
  toOpticalSlab := X.opticalSlab
  height_le := X.datum.le_one
  one_le := C.one_le_K
  n_mem q hq := X.lapse q.1 hq q.2
  near := X.near
  charts := .ofTransported X.charts

/-- The fields and measures of the charted slab are those of the prefix. -/
theorem charted_spec (q : Event) (t v : ℝ) (θ : Sphere) :
    X.charted.slab = X.datum.slab ∧ X.charted.phase = X.phase ∧
    X.charted.N q θ = X.N q θ ∧ X.charted.dV = X.dV ∧
    X.charted.face v θ = X.faceMeasure v θ ∧ X.charted.area t v θ = X.area t v θ ∧
    (X.charted.charts.chart θ).x = (X.charts.chart θ).x ∧
    (X.charted.charts.chart θ).y = (X.charts.chart θ).y :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ### Comparison constants -/

/-- The metric of the prefix is between `K⁻¹` and `K` in the normal labels and in the transported
labels `(v,y)` of every angle. -/
structure ComparedAt (K : ℝ) : Prop where
  one_le : 1 ≤ K
  compared : Compared X.datum.slab K
  label : ∀ θ, ∀ t ∈ Icc 0 S, ∀ z w : ℝ × Plane, let a := X.charts.chart θ
    K⁻¹ * (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤
        X.datum.slab.slice (t,a.x t z) (fderiv ℝ (a.x t) z w) (fderiv ℝ (a.x t) z w) ∧
      X.datum.slab.slice (t,a.x t z) (fderiv ℝ (a.x t) z w) (fderiv ℝ (a.x t) z w) ≤
        K * (w.1 ^ 2 + ‖w.2‖ ^ 2)

/-- The comparisons hold with the constant of the prefix choices. -/
theorem comparedAt : X.ComparedAt C.K where
  one_le := C.one_le_K
  compared := X.compared
  label θ := (X.charts.chart θ).label

variable {X}

/-- They hold with the constant `K_f` of the ordinary face data. -/
theorem FaceInput.comparedAt {Kf Raff : ℝ} (h : X.FaceInput Kf Raff) : X.ComparedAt Kf where
  one_le := h.one_le
  compared := h.compared
  label := h.label

/-- Larger constants are allowed. -/
theorem ComparedAt.mono {K K' : ℝ} (h : X.ComparedAt K) (hK : K ≤ K') : X.ComparedAt K' := by
  have hi : K'⁻¹ ≤ K⁻¹ := inv_anti₀ (zero_lt_one.trans_le h.one_le) hK
  exact {
    one_le := h.one_le.trans hK
    compared := fun q hq w => ⟨(mul_le_mul_of_nonneg_right hi (by positivity)).trans
      (h.compared q hq w).1,(h.compared q hq w).2.trans
        (mul_le_mul_of_nonneg_right hK (by positivity))⟩
    label := fun θ t ht z w => ⟨(mul_le_mul_of_nonneg_right hi (by positivity)).trans
      (h.label θ t ht z w).1,(h.label θ t ht z w).2.trans
        (mul_le_mul_of_nonneg_right hK (by positivity))⟩ }

variable (X)

/-- The geometric part of the transport records with a comparison constant `K`, on the same product
with the same phase and transported charts. -/
def transportAt {K : ℝ} (h : X.ComparedAt K) : Transport S K where
  toOpticalSlab := X.opticalSlab
  height_le := X.datum.le_one
  one_le := h.one_le
  maximal := X.datum.maximal
  vacuum := X.datum.vacuum
  n_mem q hq := X.lapse q.1 hq q.2
  b_mem := X.transport.b_mem
  compared := h.compared
  chart θ := { X.charts.chart θ with label := h.label θ }

/-- With the constant of the prefix choices this is the transport slab of the prefix. -/
theorem transportAt_self : X.transportAt X.comparedAt = X.transport := rfl

/-- The cutoff `χ₀` and the size `η` with a bound `K_sh` for the coordinate derivative. -/
def localizerAt {Ksh : ℝ} (h₁ : 1 ≤ Ksh) (h : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) : Localizer Ksh where
  ε := η
  pos := X.size.1
  le := X.size.2
  one_le := h₁
  χ₀ := C.χ₀
  smooth := C.smooth
  range := C.range
  slope := h

/-- The symbol of the transport records is `f = χ₀τ(b-1)^p`. -/
theorem symbolAt {K Ksh : ℝ} (hK : X.ComparedAt K) (h₁ : 1 ≤ Ksh)
    (h : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) (r : ℕ) (q : Event) (θ : Sphere) :
    (X.transportAt hK).symbol (X.localizerAt h₁ h) r q θ = X.f r q θ := rfl

/-! ### The frame of the slices -/

/-- The orthonormal frame of the slices, by the process of Gram and Schmidt from the coordinate
vectors of the normal labels. -/
def frame : SliceFrame X.datum.slab := (CapInputs.exists_smooth_frame X.datum.slab).choose

/-- The frame is the one of the Gram–Schmidt formulas and is smooth on the closed slab. -/
theorem frame_spec (i : Fin 3) : (∀ q : Event, q.1 ∈ Icc 0 S →
      X.frame.basis q i = TransportCap.Ortho.triple (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (X.datum.slab.slice q) i) ∧
      ContDiffOn ℝ ∞ (fun q => X.frame.basis q i) (side (Icc 0 S) Space) :=
  (CapInputs.exists_smooth_frame X.datum.slab).choose_spec i

/-! ### The interval of physical labels -/

/-- Off the closed interval `[lo,hi]` of the labels `u_ω` every symbol `f = χ₀τ(b-1)^p` vanishes, at
every angle and at every point of the closed slab. -/
structure LabelInterval (lo hi : ℝ) : Prop where
  le : lo ≤ hi
  off : ∀ (r : ℕ) (q : Event), q.1 ∈ Icc 0 S → ∀ θ, X.phase.phase θ q ∉ Icc lo hi → X.f r q θ = 0

namespace LabelInterval

variable {X} {lo hi : ℝ} (h : X.LabelInterval lo hi)
include h

theorem eventually (r : ℕ) (θ : Sphere) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (hθ : X.phase.phase θ q ∉ Icc lo hi) :
    (fun q => X.f r q θ) =ᶠ[𝓝[side (Icc 0 S) Space] q] fun _ => 0 := by
  have hu : ContinuousOn (fun q : Event => X.phase.phase θ q) (side (Icc 0 S) Space) :=
    (PhaseSlab.joint_continuousOn (PhaseSlab.joint_u (P := X.phase))).comp
      (f := fun z : Event => (z,θ)) (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  filter_upwards [self_mem_nhdsWithin,
    hu q ⟨hq,mem_univ _⟩ (isClosed_Icc.isOpen_compl.mem_nhds hθ)] with z hz hz'
  exact h.off r z hz.1 θ hz'

/-- Off the closed interval the derivatives of all orders vanish, with one-sided time derivatives at
the time faces. -/
theorem jets (r : ℕ) (θ : Sphere) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (hθ : X.phase.phase θ q ∉ Icc lo hi) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun q => X.f r q θ) (side (Icc 0 S) Space) q = 0 := by
  rw [(h.eventually r θ hq hθ).iteratedFDerivWithin_eq (h.off r q hq θ hθ) k,
    iteratedFDerivWithin_fun_zero]
  rfl

/-- In particular the spacetime differential of the symbol vanishes off the closed interval. -/
theorem diff_off (r : ℕ) (θ : Sphere) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (hθ : X.phase.phase θ q ∉ Icc lo hi) :
    NormalSlab.diff (E := Space) X.time (fun q => X.f r q θ) q = 0 := by
  change fderivWithin ℝ (fun q => X.f r q θ) (side (Icc 0 S) Space) q = 0
  rw [(h.eventually r θ hq hθ).fderivWithin_eq (h.off r q hq θ hθ)]
  exact fderivWithin_const_apply _

/-- The symbol `f = χ₀τ(b-1)^r` with the common label interval, as data of the cap records. -/
def symbol (r : ℕ) : SymbolData X.charted where
  R := C.R
  pos := C.R_pos
  χ₀ := C.χ₀
  smooth := C.smooth
  mem := C.range
  one := C.one
  zero := C.zero
  η := η
  η_mem := X.size
  p := r
  lo := lo
  hi := hi
  lo_le := h.le
  off q hq θ hθ := h.off r q hq θ hθ

theorem symbol_spec (r : ℕ) (q : Event) (θ : Sphere) :
    (h.symbol r).f q θ = X.f r q θ ∧ (h.symbol r).e = X.e r ∧ (h.symbol r).η = η ∧
      (h.symbol r).χ₀ = C.χ₀ := ⟨rfl,rfl,rfl,rfl⟩

end LabelInterval
end Curvature.Aggregation.SignedPrefix
