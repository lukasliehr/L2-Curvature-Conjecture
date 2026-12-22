import Curvature.Optical.AngularGeometry.MixedNorms
import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.Buffer.Rays
import Curvature.Optical.PhaseSlab.Lengths
import Curvature.Optical.PhaseSlab.Slots

/-!
# Fields and measures on one prepared face

`st:fd093-1:face`. A face is a level of the increasing phase at one angle, with a round orthonormal
identification of the label plane. Its points are `X_t(y) = Ψ_{t,ω}⁻¹(v,y)`, which is the chart of
the signed phase `-u` at the labels `(-v,-y)`. The bulk norms use the face measure `dt dA_t` or
`n dt dA_t`, and the mixed norms use `dt` and `dy`. All norms take values in `[0,∞]`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label)
open PhaseSlab (projN covE length₁ length₂)
open Sharp (X time slab)

/-- A face `{u_ω = v}` with a round orthonormal basis of the angular plane at `ω`. -/
structure Face where
  v : ℝ
  θ : Sphere
  a : AngularBasis θ

namespace Face

variable (f : Face) {S Λ : ℝ} (B : BufferSlab S Λ)

/-! ### The section, the face and the two charts -/

/-- The section `P_t` of the face. -/
def cut (t : ℝ) : Set Space := PhaseSlab.cut B.phase t f.v f.θ

/-- The face `H = ⋃_t P_t`. -/
def sheet : Set (ℝ × Space) := PhaseSlab.sheet B.phase f.v f.θ

/-- The point `X_t(y) = Ψ_{t,ω}⁻¹(v,y)` of the face. -/
def point (z : ℝ × X) : Space := B.chart f.a (z.1,(f.v,z.2))

/-- The optical chart `(t,y) ↦ (t,X_t(y))` of the face. -/
def chart (z : ℝ × X) : ℝ × Space := (z.1,f.point B z)

/-- The transported label `y = d_ωu` in the round basis. -/
def labels (p : ℝ × Space) : X := ((label f.a).symm (Ψ B.u p.1 f.θ p.2)).2

/-- The inverse `Φ_t⁻` of `(U₋,d_ωU₋)` on a slice, for the signed phase `U₋ = -u`. -/
def signedInverse (p : ℝ × (ℝ × X)) : Space :=
  Function.invFun (Ψ B.neg p.1 f.θ) (label f.a p.2)

/-! ### Fields -/

/-- `a_N = g(∇log n,N)`. -/
def aN (p : ℝ × Space) : ℝ := (B.phase.jet p f.θ).qn

/-- `a_P`, the restriction of `d log n` to the section, extended by projection. -/
def aP (p : ℝ × Space) : Lin (ℝ × Space) ℝ := (B.phase.jet p f.θ).v

/-- `δ = k(N,N)`. -/
def delta (p : ℝ × Space) : ℝ := (B.phase.jet p f.θ).delta

/-- `d = δ - a_N`. -/
def d (p : ℝ × Space) : ℝ := (B.phase.jet p f.θ).d

/-- `κ = k(N,·)` on the section, extended by projection. -/
def kappa (p : ℝ × Space) : Lin (ℝ × Space) ℝ := (B.phase.jet p f.θ).kappa

/-- `κ̄ = κ - a_P`. -/
def kappaBar (p : ℝ × Space) : Lin (ℝ × Space) ℝ := (B.phase.jet p f.θ).U

/-- `k_P = k` on the section, extended by projection. -/
def kP (p : ℝ × Space) : Form (ℝ × Space) := (B.phase.jet p f.θ).eta

/-- `χ(X,Y) = g(D_XL,Y)` on the section, extended by projection. -/
def chi (p : ℝ × Space) : Form (ℝ × Space) := (B.phase.jet p f.θ).chi

/-- `ζ = κ + d_P log b`, extended by projection. -/
def zeta (p : ℝ × Space) : Lin (ℝ × Space) ℝ := (B.phase.jet p f.θ).zeta

/-- `A = d_ωN`. -/
def A (p : ℝ × Space) : planeAt f.θ →L[ℝ] Space := B.dN p f.θ

/-- `G = A*gA`. -/
def G (p : ℝ × Space) : planeAt f.θ →L[ℝ] planeAt f.θ →L[ℝ] ℝ := B.G p f.θ

/-- `H_G = G - σ`. -/
def HG (p : ℝ × Space) : planeAt f.θ →L[ℝ] planeAt f.θ →L[ℝ] ℝ :=
  PhaseSlab.normalE B.phase p f.θ

/-- `C = Π∇^σd_ωN`. -/
def C (p : ℝ × Space) : planeAt f.θ →L[ℝ] planeAt f.θ →L[ℝ] Space :=
  PhaseSlab.normalC B.phase p f.θ

/-- `p = d_ωb`. -/
def db (p : ℝ × Space) : planeAt f.θ →L[ℝ] ℝ := B.db p f.θ

/-- `q = ∇^σp`. -/
def hb (p : ℝ × Space) : planeAt f.θ →L[ℝ] planeAt f.θ →L[ℝ] ℝ :=
  PhaseSlab.roundH (B.b p) f.θ

/-- `d_ωχ` for the projected extension of `χ`, with both spatial slots retained. -/
def dchi (p : ℝ × Space) : planeAt f.θ →L[ℝ] Form (ℝ × Space) :=
  angularD (fun ν => (B.phase.jet p ν).chi) f.θ

/-- `d_ωζ` for the projected extension of `ζ`. -/
def dzeta (p : ℝ × Space) : planeAt f.θ →L[ℝ] Lin (ℝ × Space) ℝ :=
  angularD (fun ν => (B.phase.jet p ν).zeta) f.θ

/-- `d_Pp`, the differential of `d_ωb` in space with values in the fixed plane `T*_ωS²`, restricted
to the section and extended by projection. -/
def dPb (p : ℝ × Space) : planeAt f.θ →L[ℝ] Lin (ℝ × Space) ℝ :=
  ((diff (Time.Domain.closedInterval B.pos) (fun q => B.db q f.θ) p).comp
    (B.phase.proj p f.θ)).flip

/-- `D_P(A[e])`, the derivative of the slice field `A[e]` for the slice connection. -/
def nablaA (p : ℝ × Space) (e : planeAt f.θ) : Space →L[ℝ] Space :=
  (covE B.slab p fun q => f.A B q e).comp (.inr ℝ ℝ Space)

/-! ### Measures and norms -/

/-- The induced area `dA_t` of the section, as a measure on the slice. -/
def area (t : ℝ) : Measure Space := PhaseSlab.sectionArea B.phase t f.v f.θ

/-- The face measure `dt dA_t`. -/
def measure : Measure (ℝ × Space) := PhaseSlab.face B.phase f.v f.θ

/-- The weighted face measure `n dt dA_t`. -/
def weighted : Measure (ℝ × Space) :=
  (f.measure B).withDensity fun p => ENNReal.ofReal (B.slab.n p)

/-- The area density `J_t(y)` in the optical chart. -/
def density (z : ℝ × X) : ℝ := B.areaDensity f.a (z.1,(f.v,z.2))

variable (F : ℝ × Space → ℝ≥0∞)

/-- The norm in `L²(P_t)` for the induced area. -/
def sectionNorm (t : ℝ) : ℝ≥0∞ := eLpNorm (fun x => F (t,x)) 2 (f.area B t)

/-- The bulk norm `‖F‖₂` for `dt dA_t`. -/
def norm₂ : ℝ≥0∞ := eLpNorm F 2 (f.measure B)

/-- The bulk norm in `L²` for `n dt dA_t`. -/
def weightedNorm : ℝ≥0∞ := eLpNorm F 2 (f.weighted B)

/-- `‖F‖_𝒯 = ‖F‖_{L²_yL^∞_t}` in the optical chart, with essential suprema in time. -/
def normT : ℝ≥0∞ := ChartNorm.S.eval S 1 (F ∘ f.chart B)

/-- `Q(F) = ‖F‖_{L^∞_yL²_t}` in the optical chart, with the essential supremum in y. -/
def normQ : ℝ≥0∞ := ChartNorm.Q.eval S 1 (F ∘ f.chart B)

/-- `‖F‖_{2,1} = ‖F‖_{L²_yL¹_t}` in the optical chart. -/
def norm₂₁ : ℝ≥0∞ := (∫⁻ y, (∫⁻ t, F (f.chart B (t,y)) ∂time S) ^ (2:ℝ)) ^ (1/2:ℝ)

/-- A list of fields has the sum of the individual norms. -/
def listNorm {ι : Type*} [Fintype ι] (N : (ℝ × Space → ℝ≥0∞) → ℝ≥0∞) (F : ι → ℝ × Space → ℝ≥0∞) :
    ℝ≥0∞ := ∑ i, N (F i)

/-! ### Assertions of the definition -/

variable {F}

/-- `(U₋,d_ωU₋) = -Ψ` on every slice, and the face is the level `-v` of `U₋`. -/
theorem signed_map (t : ℝ) (x : Space) : Ψ B.neg t f.θ x = -Ψ B.u t f.θ x ∧
    (x ∈ f.cut B t ↔ B.neg (t,x,f.θ) = -f.v) :=
  ⟨B.optical_neg f.θ t x,neg_inj.symm⟩

theorem mem_sheet {p : ℝ × Space} : p ∈ f.sheet B ↔ p.1 ∈ Icc 0 S ∧ p.2 ∈ f.cut B p.1 := Iff.rfl

/-- `Ψ_{t,ω}⁻¹(v,y) = Φ_t⁻(-v,-y)`. -/
theorem signed_chart {A : ℝ} (h : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S) (y : X) :
    f.point B (t,y) = f.signedInverse B (t,(-f.v,-y)) := by
  obtain ⟨e,he⟩ := h.diffeo t ht f.θ
  have hi : Function.Injective (Ψ B.neg t f.θ) := fun x x' hx => by
    rw [B.optical_neg,B.optical_neg,neg_inj,← he,← he] at hx
    exact e.injective hx
  have h1 : Ψ B.neg t f.θ (f.point B (t,y)) = label f.a (-f.v,-y) := by
    rw [B.optical_neg]
    change -Ψ B.u t f.θ (B.X f.θ (t,label f.a (f.v,y))) = _
    rw [h.right f.θ ht,← map_neg]
    rfl
  exact hi ((h1.trans (Function.invFun_eq ⟨_,h1⟩).symm))

/-- The weighted bulk norm uses `n dt dA_t`. -/
theorem lintegral_weighted {g : ℝ × Space → ℝ≥0∞} (hg : Measurable g)
    (hn : AEMeasurable (fun p => ENNReal.ofReal (B.slab.n p)) (f.measure B)) :
    ∫⁻ p, g p ∂f.weighted B = ∫⁻ p, ENNReal.ofReal (B.slab.n p) * g p ∂f.measure B :=
  lintegral_withDensity_eq_lintegral_mul₀ hn hg.aemeasurable

end Face
end Curvature.Optical.Buffer
