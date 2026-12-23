import Curvature.Aggregation.SpectralSum.Gradients
import Curvature.Aggregation.SpectralSum.Operators

/-!
# Symbols and measures for the physical error

Definition `st:fd147-1:operators`. For a datum of Definition `st:fm147-2:physical-data` the phase is
`u = u₋`. The fields `T, b, N, L, B, c`, the scalars `a_m = χ₀cβ^m`, `f_m = -ba_m` and the
measures are those of the signed prefix. The operators are `U_{m,r} = A_{a_m N^{⊗r}}`,
`E_{m,r} = A_{(1-χ₀)cβ^m N^{⊗r}}` and `T_{m,r} = A_{cβ^m N^{⊗r}} = U_{m,r} + E_{m,r}`. The second is
the integral of the exterior lemma, and `A_{b⁻¹f_m}(η_ν h) = V_ν`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PhysicalData

open Angular (Space Sphere σ)
open AssembledError (diffSquare)
open Optical.AngularGeometry (one two)
open Optical.Buffer (SliceFrame)
open Optical.Lapse.FixedExterior (operator)
open Optical.NormalData (minus)
open Optical.PhaseSlab (size)
open Spectral hiding annulus
open SpectralSum

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B} {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)
    {δ A : ℝ} {h : Space → ℂ} {x : ℝ × Space}

/-- The chosen increasing phase is `u₋`. -/
theorem phase_fun : D.phase.u = D.datum.u minus := funext fun q => D.phase_eq (q.1,q.2.1) q.2.2

/-! ### Fields, scalars and measures -/

/-- The fields of the minus phase on the closed slab `[0,S] × ℝ³`, `0 < S ≤ 1`. Here
`T = n⁻¹∂_t`, `b = |∇u|⁻¹`, `N = -b∇u`, `L = T + N`, `B = T - N`, `c = □u`, and the equation is
`𝐠⁻¹(du,du) = -(Tu)² + |d_xu|² = 0` with `Tu > 0`. -/
theorem fields (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    let u : ℝ × Space → ℝ := fun q => D.datum.u minus (q.1,q.2,θ)
    let g := D.datum.slab
    (0 < S ∧ S ≤ 1) ∧ g.T x = ((g.n x)⁻¹,0) ∧ D.b x θ = (g.length x (g.grad x u))⁻¹ ∧
    D.N x θ = -(D.b x θ • g.grad x u) ∧ D.L x θ = g.T x + ((0:ℝ),D.N x θ) ∧
    D.phase.B x θ = g.T x - ((0:ℝ),D.N x θ) ∧
    D.wave x θ = Optical.SlabCalculus.box g u x ∧ D.wave x θ = -((D.b x θ)⁻¹ * D.tau x θ) ∧
    g.rate x u = g.length x (g.grad x u) ∧ 0 < g.rate x u ∧ diffSquare g u x = 0 ∧
    -(g.rate x u) ^ 2 + g.length x (g.grad x u) ^ 2 = 0 := by
  intro u g
  have hu : D.phase.phase θ = u := funext fun q => D.phase_eq q θ
  obtain ⟨h1,h2,h3,h4,-,-⟩ := D.optical hx θ
  obtain ⟨h5,h6⟩ := D.eikonal hx θ
  rw [hu] at h1 h2 h3 h4 h5 h6
  exact ⟨⟨D.datum.pos,D.datum.le_one⟩,rfl,h3,h4,rfl,rfl,(D.wave_minus hx θ).1,(D.wave_minus hx θ).2,
    h1,h2,h5,h6⟩

/-- The scalars `e_m = ηκ^m`, `a_m = χ₀cβ^m` and `f_m = -ba_m = χ₀τβ^m`, `κ = 1/64`, `β = b - 1`,
with `|β| ≤ κ/2`. The amplitude `b⁻¹f_m = -a_m` is the one of the cap fields `V_ν`, also at
`m = 0`. -/
theorem scalars (hx : x.1 ∈ Icc 0 S) (θ : Sphere) (m : ℕ) :
    D.e m = η * (1/64) ^ m ∧ D.aSymbol m x θ = C.χ₀ x.2 * D.wave x θ * (D.b x θ - 1) ^ m ∧
    D.f m x θ = -(D.b x θ * D.aSymbol m x θ) ∧
    D.f m x θ = C.χ₀ x.2 * D.tau x θ * (D.b x θ - 1) ^ m ∧
    D.amplitude m x θ = (D.b x θ)⁻¹ * D.f m x θ ∧ D.amplitude m x θ = -D.aSymbol m x θ ∧
    |D.b x θ - 1| ≤ 1/64/2 ∧ 1/2 ≤ D.b x θ ∧ D.b x θ ≤ 2 :=
  ⟨rfl,rfl,D.f_eq hx θ m,rfl,rfl,D.amplitude_eq hx θ m,D.lapse_near hx θ⟩

/-- The measures `dV₀ = dt dμ_t`, `dV = n dV₀`, `dA_t` on the sections and `dt dA_t` on the faces
`H_{v,ω} = {(t,x) : x ∈ P_{t,v,ω}}`, `P_{t,v,ω} = {x : u(t,x,ω) = v}`. -/
theorem measure_formulas {f : ℝ × Space → ℝ≥0∞} (hf : Measurable f) (θ : Sphere) :
    D.dV = D.dV₀.withDensity (fun x => ENNReal.ofReal (D.datum.slab.n x)) ∧
    (∫⁻ x, f x ∂D.dV₀ = ∫⁻ t in Icc 0 S, ∫⁻ y, f (t,y) ∂D.sliceMeasure t) ∧
    (∀ t v, D.cut t v θ = {y | D.datum.u minus (t,y,θ) = v}) ∧
    (∀ v, D.sheet v θ = {x | x.1 ∈ Icc 0 S ∧ x.2 ∈ D.cut x.1 v θ}) ∧
    ∀ v, ∫⁻ x, f x ∂D.faceMeasure v θ = ∫⁻ t in Icc 0 S, ∫⁻ y, f (t,y) ∂D.area t v θ :=
  ⟨rfl,(D.measures hf θ).2.1,fun t v => ext fun y => by
    change D.phase.u (t,y,θ) = v ↔ _
    rw [D.phase_fun]
    rfl,fun _ => rfl,(D.measures hf θ).2.2.1⟩

/-- For `η ≤ η_sym` the section bounds of field (2) hold in own form on the faces. -/
theorem own_bounds (hη : η ≤ C.tests.ηsym) :
    D.ownNorm (fun x θ => ‖D.opticalSlab.gradLength (fun q => D.b q θ) x‖ₑ) +
      D.ownNorm (fun x θ => ‖size D.datum.slab x (two (D.normalGrad x θ))‖ₑ) ≤
        ENNReal.ofReal (C.tests.phys * η) ∧
    ∀ m : ℕ, D.supNorm (fun x θ => ‖D.f m x θ‖ₑ) +
      D.ownNorm (fun x θ => ‖D.opticalSlab.gradLength (fun q => D.f m q θ) x‖ₑ) ≤
        ENNReal.ofReal (C.tests.phys * D.e m) := (D.bounds hη).own

/-! ### The operators -/

/-- `U_{m,r}h = A_{a_m N^{⊗r}}h` with `a_m = χ₀cβ^m`, a covariant tensor with the normal lowered. -/
def innerOp (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) : (ℝ × Space) [×r]→L[ℝ] ℂ :=
  operator D.datum.slab (D.datum.u minus) (fun y => (C.χ₀ y : ℂ)) m r h x

/-- `E_{m,r}h = A_{(1-χ₀)cβ^m N^{⊗r}}h`, the integral of the exterior lemma. -/
def outerOp (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) : (ℝ × Space) [×r]→L[ℝ] ℂ :=
  operator D.datum.slab (D.datum.u minus) C.outer m r h x

/-- `T_{m,r}h = A_{cβ^m N^{⊗r}}h`. -/
def fullOp (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) : (ℝ × Space) [×r]→L[ℝ] ℂ :=
  operator D.datum.slab (D.datum.u minus) (fun _ => 1) m r h x

/-- The integral of the exterior lemma with a cutoff `q` is `A_{qcβ^m N^{⊗r}}`. -/
theorem operator_synth (q : Space → ℂ) (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) :
    operator D.datum.slab (D.datum.u minus) q m r h x = D.synth (D.tensorAmp (fun x θ =>
      q x.2 * (D.wave x θ : ℂ) * (((D.b x θ - 1) ^ m : ℝ) : ℂ)) r) h x := by
  rw [← D.phase_fun]
  rfl

theorem innerOp_eq (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) : D.innerOp m r h x =
    D.synth (D.tensorAmp (fun x θ => (D.aSymbol m x θ : ℂ)) r) h x := by
  refine (D.operator_synth _ m r h x).trans (D.synth_amplitude (fun θ => ?_) h)
  simp only [SignedPrefix.tensorAmp,SignedPrefix.aSymbol,Complex.ofReal_mul]

theorem outerOp_eq (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) : D.outerOp m r h x =
    D.synth (D.tensorAmp (fun x θ =>
      (((1 - C.χ₀ x.2) * D.wave x θ * (D.b x θ - 1) ^ m : ℝ) : ℂ)) r) h x := by
  refine (D.operator_synth _ m r h x).trans (D.synth_amplitude (fun θ => ?_) h)
  simp only [SignedPrefix.tensorAmp,PrefixChoices.outer,Complex.ofReal_mul]

theorem fullOp_eq (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) : D.fullOp m r h x =
    D.synth (D.tensorAmp (fun x θ => ((D.wave x θ * (D.b x θ - 1) ^ m : ℝ) : ℂ)) r) h x := by
  refine (D.operator_synth _ m r h x).trans (D.synth_amplitude (fun θ => ?_) h)
  simp only [SignedPrefix.tensorAmp,one_mul,Complex.ofReal_mul]

/-- The cap fields are `V_ν = A_{b⁻¹f_m}(η_ν h)`. -/
theorem cap_synth (j m : ℕ) (h : Space → ℂ) (ν : Sphere) (x : ℝ × Space) : D.V j m h ν x =
    D.synth (fun x θ => (((D.b x θ)⁻¹ * D.f m x θ : ℝ) : ℂ))
      (angularMul ((D.system j).η ν) h) x := rfl

section Point

variable (hx : x.1 ∈ Icc 0 S)
include hx

theorem symbol_fibre (m : ℕ) : Continuous fun θ => (D.aSymbol m x θ : ℂ) :=
  Complex.continuous_ofReal.comp ((D.aSymbol_smooth m).fibre hx)

variable (hh : Integrable h)
include hh

/-- `T_{m,r}h = U_{m,r}h + E_{m,r}h`. -/
theorem full_split (m r : ℕ) : D.fullOp m r h x = D.innerOp m r h x + D.outerOp m r h x := by
  have h2 : Continuous fun θ => (((1 - C.χ₀ x.2) * D.wave x θ * (D.b x θ - 1) ^ m : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul (D.wave_smooth.fibre hx)).mul
      (((D.lapse_smooth.fibre hx).sub continuous_const).pow m))
  have h3 := D.synth_combine hx (D.tensorAmp_continuous (q := fun x θ => (D.aSymbol m x θ : ℂ)) hx
    (D.symbol_fibre hx m) r) (D.tensorAmp_continuous (q := fun x θ =>
      (((1 - C.χ₀ x.2) * D.wave x θ * (D.b x θ - 1) ^ m : ℝ) : ℂ)) hx h2 r) hh 1 1
  rw [one_smul,one_smul,← D.innerOp_eq,← D.outerOp_eq] at h3
  rw [← h3,D.fullOp_eq]
  refine D.synth_amplitude (fun θ => ?_) h
  have h4 : ((D.wave x θ * (D.b x θ - 1) ^ m : ℝ) : ℂ) = (D.aSymbol m x θ : ℂ) +
      (((1 - C.χ₀ x.2) * D.wave x θ * (D.b x θ - 1) ^ m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add,SignedPrefix.aSymbol]
    congr 1
    ring
  simp only [SignedPrefix.tensorAmp,one_smul]
  rw [h4]
  exact add_smul (R := ℂ) (M := (ℝ × Space) [×r]→L[ℝ] ℂ) _ _ _

/-- `|U_{m,0}h| = |A_{a_m}h|`. -/
theorem inner_length_zero (m : ℕ) : size D.datum.slab x (D.innerOp m 0 h x) =
    ‖D.synth (fun x θ => (D.aSymbol m x θ : ℂ)) h x‖ := by
  rw [D.innerOp_eq]
  exact D.size_tensor_zero hx (D.symbol_fibre hx m) hh

/-- `|U_{m,1}h|² = ∑_k |A_{a_m g(N,E_k)}h|²` in the adapted frame. -/
theorem inner_length_one (F : SliceFrame D.datum.slab) (m : ℕ) :
    size D.datum.slab x (D.innerOp m 1 h x) ^ 2 = ∑ k, ‖D.synth (fun x θ =>
      ((D.aSymbol m x θ * D.datum.slab.slice x (D.N x θ) (F.E k x) : ℝ) : ℂ)) h x‖ ^ 2 := by
  rw [D.innerOp_eq,D.size_tensor_one (q := fun x θ => (D.aSymbol m x θ : ℂ)) hx
    (D.symbol_fibre hx m) hh F]
  simp only [Complex.ofReal_mul]

/-- `|U_{m,1}h|` is the length of the complexified vector `A_{a_mN}h`. -/
theorem inner_length_vector (m : ℕ) : size D.datum.slab x (D.innerOp m 1 h x) =
    vecLength D.datum.slab x
      (D.synth (fun x θ => scaled (D.aSymbol m x θ) (D.N x θ)) h x) := by
  rw [D.innerOp_eq]
  exact D.size_tensor_vector (q := fun x θ => (D.aSymbol m x θ : ℂ)) hx (D.symbol_fibre hx m) hh

end Point

/-- `A_{b⁻¹f_m}h = -A_{a_m}h` on the closed slab. -/
theorem synth_symbol (hx : x.1 ∈ Icc 0 S) (m : ℕ) (h : Space → ℂ) :
    D.synth (fun x θ => (D.amplitude m x θ : ℂ)) h x =
      -D.synth (fun x θ => (D.aSymbol m x θ : ℂ)) h x := by
  rw [← neg_one_smul ℂ,← D.synth_smul]
  refine D.synth_amplitude (fun θ => ?_) h
  rw [D.amplitude_eq hx θ m,Complex.ofReal_neg,neg_one_smul]

end Curvature.Aggregation.PhysicalData
