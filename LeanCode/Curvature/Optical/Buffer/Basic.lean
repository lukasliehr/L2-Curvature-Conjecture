import Curvature.Dispersive.Phase.Angular
import Curvature.Initial.SelectedAngular.Basic
import Curvature.Optical.NormalData.Phase
import Curvature.Optical.PhaseSlab.Faces

/-!
# Buffer inputs

Definition `st:fm093-2:buffer-input`. The slab, the optical charts, the alignment with the flat
directions and the small angle-independent frame are separate structures with their numerical
constants as parameters, since several callers use only the geometry and the first field. The
optical map is `NormalData.Ψ`, with values in `ℝ ⊕ T*_ωS²` and the dual round norm.
-/

open Filter Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (OpticalSlab sliceVolume)
open NormalData (Ψ)
open Dispersive (angularD)
open Initial.SelectedAngular (roundSize)

section MapNorm

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

/-- The operator norm of a linear map into a tangent space `(T_xΣ, h(t))`. -/
def mapNorm (D : NormalSlab J E M) (p : ℝ × M) (B : F →L[ℝ] E) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ v, D.length p (B v) ≤ c * ‖v‖}

variable (D : NormalSlab J E M) (p : ℝ × M) (B : F →L[ℝ] E)

theorem length_nonneg (v : E) : 0 ≤ D.length p v := Real.sqrt_nonneg _

theorem mapNorm_nonneg : 0 ≤ mapNorm D p B := Real.sInf_nonneg fun _ h => h.1

/-- The metric length is bounded by a multiple of the norm of the model. -/
theorem length_le (v : E) : D.length p v ≤ √‖D.slice p‖ * ‖v‖ := by
  have h : D.slice p v v ≤ ‖D.slice p‖ * ‖v‖^2 := by
    refine (le_abs_self _).trans ((D.slice p).le_opNorm₂ v v |>.trans_eq ?_)
    ring
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (norm_nonneg _),Real.sqrt_sq (norm_nonneg v)]

/-- The defining bound of the operator norm. -/
theorem le_mapNorm (v : F) : D.length p (B v) ≤ mapNorm D p B * ‖v‖ := by
  have hne : {c | 0 ≤ c ∧ ∀ v, D.length p (B v) ≤ c * ‖v‖}.Nonempty :=
    ⟨√‖D.slice p‖ * ‖B‖,by positivity,fun v => (length_le D p _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (B.le_opNorm v) (Real.sqrt_nonneg _))⟩
  rcases (norm_nonneg v).eq_or_lt with h | h
  · obtain ⟨c,hc⟩ := hne
    have := hc.2 v
    rwa [← h,mul_zero] at this ⊢
  · rw [← div_le_iff₀ h]
    exact le_csInf hne fun c hc => (div_le_iff₀ h).mpr (hc.2 v)

theorem mapNorm_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, D.length p (B v) ≤ c * ‖v‖) :
    mapNorm D p B ≤ c := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hc,h⟩

end MapNorm

/-- The geometry of a buffer input. It is a smooth maximal vacuum normal product with an
increasing phase over `[0,S] × ℝ³`, with `1/2 ≤ n ≤ 1` and `Λ⁻¹I ≤ g_t ≤ ΛI`. -/
structure BufferSlab (S Λ : ℝ) extends OpticalSlab S Space where
  S_le : S ≤ 1
  one_le_Λ : 1 ≤ Λ
  vacuum : slab.Vacuum
  maximal : slab.Maximal
  lapse : ∀ t ∈ Icc 0 S, ∀ x, slab.n (t,x) ∈ Icc (1/2 : ℝ) 1
  lower : ∀ t ∈ Icc 0 S, ∀ x v : Space, Λ⁻¹ * ‖v‖^2 ≤ slab.slice (t,x) v v
  upper : ∀ t ∈ Icc 0 S, ∀ x v : Space, slab.slice (t,x) v v ≤ Λ * ‖v‖^2

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The phase as a function on `ℝ × ℝ³ × S²`. -/
abbrev u : NormalData.Family := B.phase.u

/-- The unit normal `N_ω = -b∇u` as a slice vector. -/
abbrev N (p : ℝ × Space) (θ : Sphere) : Space := PhaseSlab.normal B.phase p θ

/-- The null lapse. -/
abbrev b (p : ℝ × Space) (θ : Sphere) : ℝ := B.phase.b p θ

/-- The angular derivative `d_ωN` at a fixed point, a map from `T_ωS²` to `T_xΣ_t`. -/
def dN (p : ℝ × Space) (θ : Sphere) : planeAt θ →L[ℝ] Space := angularD (B.N p) θ

/-- The angular derivative `d_ωb`. -/
def db (p : ℝ × Space) (θ : Sphere) : planeAt θ →L[ℝ] ℝ := angularD (B.b p) θ

/-- The Gram form `G_ω(v,w) = g_t(d_ωN[v],d_ωN[w])`. -/
def G (p : ℝ × Space) (θ : Sphere) : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ :=
  (B.slab.slice p).bilinearComp (B.dN p θ) (B.dN p θ)

theorem G_apply (p : ℝ × Space) (θ : Sphere) (v w : planeAt θ) :
    B.G p θ v w = B.slab.slice p (B.dN p θ v) (B.dN p θ w) := rfl

/-- Field (1) of a buffer input. The maps `Ψ_{t,ω} = (u_ω,d_ωu)` are diffeomorphisms onto
`ℝ ⊕ T*_ωS²`, with differential and inverse differential bounded by `A`. -/
structure Charts (A : ℝ) : Prop where
  one_le : 1 ≤ A
  diffeo : ∀ t ∈ Icc 0 S, ∀ θ, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ∀ x, e x = Ψ B.u t θ x
  forward : ∀ t ∈ Icc 0 S, ∀ θ x v,
    ‖fderiv ℝ (Ψ B.u t θ) x v‖ ≤ A * B.slab.length (t,x) v
  inverse : ∀ t ∈ Icc 0 S, ∀ θ x v,
    B.slab.length (t,x) v ≤ A * ‖fderiv ℝ (Ψ B.u t θ) x v‖
  b_mem : ∀ t ∈ Icc 0 S, ∀ x θ, B.b (t,x) θ ∈ Icc A⁻¹ A
  db_le : ∀ t ∈ Icc 0 S, ∀ x θ, ‖B.db (t,x) θ‖ ≤ A
  G_lower : ∀ t ∈ Icc 0 S, ∀ x θ v, A⁻¹ * ‖v‖^2 ≤ B.G (t,x) θ v v
  G_upper : ∀ t ∈ Icc 0 S, ∀ x θ v, B.G (t,x) θ v v ≤ A * ‖v‖^2
  chord : ∀ t ∈ Icc 0 S, ∀ x (θ ν : Sphere),
    B.slab.length (t,x) (B.N (t,x) θ - B.N (t,x) ν) ≤ A * ‖(θ : Space) - ν‖

/-- Field (2) of a buffer input, with `ε = 1/50` there. At each point the normals are aligned with
the directions of ℝ³ by an isometry, and the seed is `I₀`-close to `x·ω` in `C²(S²)`. -/
structure Aligned (ε I₀ : ℝ) : Prop where
  nonneg : 0 ≤ I₀
  frame : ∀ t ∈ Icc 0 S, ∀ x, ∃ Q : Space →L[ℝ] Space,
    (∀ v w, B.slab.slice (t,x) (Q v) (Q w) = ⟪v,w⟫) ∧ ∀ θ : Sphere,
      B.slab.length (t,x) (B.N (t,x) θ - Q θ) +
        mapNorm B.slab (t,x) (B.dN (t,x) θ - Q.comp (planeAt θ).subtypeL) ≤ ε
  seed : ∀ x, roundSize (fun z : Space × Sphere => B.u (0,z.1,z.2) - ⟪z.1,(z.2 : Space)⟫) x ≤
    ENNReal.ofReal I₀

end BufferSlab

/-- A smooth angle-independent orthonormal frame `E₁,E₂,E₃` tangent to the slices. -/
structure SliceFrame {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    (D : NormalSlab J Space M) where
  E : Fin 3 → ℝ × M → Space
  smooth : ∀ i, SmoothVector J fun p => ((0:ℝ),E i p)
  ortho : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ i j,
    D.slice p (E i p) (E j p) = if i = j then 1 else 0

namespace SliceFrame

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    {D : NormalSlab J Space M} (F : SliceFrame D)

/-- The spacetime frame with `e₀ = T` and `e_i = E_i`. -/
def vec : Fin 4 → ℝ × M → ℝ × Space :=
  Fin.cons (α := fun _ => ℝ × M → ℝ × Space) D.T fun i p => ((0:ℝ),F.E i p)

@[simp] theorem vec_zero : F.vec 0 = D.T := rfl

@[simp] theorem vec_succ (i : Fin 3) : F.vec i.succ = fun p => ((0:ℝ),F.E i p) := rfl

/-- The connection coefficients `(𝒜_μ)_{βγ} = g(D_{e_μ}e_β,e_γ)`. -/
def conn (μ β γ : Fin 4) (p : ℝ × M) : ℝ :=
  D.metric p (D.cov p (F.vec β) (F.vec μ p)) (F.vec γ p)

/-- The length of an array of functions. -/
def size {ι : Type*} [Fintype ι] (a : ι → ℝ × M → ℝ) (p : ℝ × M) : ℝ := √(∑ i, a i p^2)

/-- The length of the slice gradients of an array of functions. -/
def dsize (D : NormalSlab J Space M) {ι : Type*} [Fintype ι] (a : ι → ℝ × M → ℝ) (p : ℝ × M) :
    ℝ := √(∑ i, D.slice p (D.grad p (a i)) (D.grad p (a i)))

/-- The array `𝒜 = (𝒜₁,𝒜₂,𝒜₃)`. -/
def spatial (I : Fin 3 × Fin 4 × Fin 4) : ℝ × M → ℝ := F.conn I.1.succ I.2.1 I.2.2

/-- The array `𝒜₀`. -/
def temporal (I : Fin 4 × Fin 4) : ℝ × M → ℝ := F.conn 0 I.1 I.2

variable [IsManifold 𝓘(ℝ,Space) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

/-- The four norms `‖𝒜‖₂ + ‖∇𝒜‖₂ + ‖𝒜₀‖₄ + ‖∇𝒜₀‖₂` on a slice. -/
def total (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => size F.spatial (t,x)) 2 (sliceVolume D t) +
    eLpNorm (fun x => dsize D F.spatial (t,x)) 2 (sliceVolume D t) +
      eLpNorm (fun x => size F.temporal (t,x)) 4 (sliceVolume D t) +
        eLpNorm (fun x => dsize D F.temporal (t,x)) 2 (sliceVolume D t)

end SliceFrame

/-- A buffer input with comparison constants `Λ`, `A`, seed size `I₀`, frame constants `C`, `η`
and output radius `R`. -/
structure BufferInput (S Λ A I₀ C η R : ℝ) extends BufferSlab S Λ where
  charts : toBufferSlab.Charts A
  aligned : toBufferSlab.Aligned (1/50) I₀
  frame : SliceFrame slab
  one_le_C : 1 ≤ C
  eta_nonneg : 0 ≤ η
  small : ⨆ t ∈ Icc 0 S, frame.total t ≤ ENNReal.ofReal (C*η)
  one_le_R : 1 ≤ R
  ι : Space → ℝ
  ι_smooth : ContDiff ℝ ∞ ι
  ι_radial : ∀ x y, ‖x‖ = ‖y‖ → ι x = ι y
  ι_one : ∀ x, ‖x‖ ≤ R → ι x = 1
  ι_zero : ∀ x, 2*R ≤ ‖x‖ → ι x = 0

end Curvature.Optical.Buffer
