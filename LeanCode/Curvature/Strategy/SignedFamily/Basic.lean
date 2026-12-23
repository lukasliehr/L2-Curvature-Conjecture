import Curvature.Atoms.Setting.Family
import Curvature.Strategy.Bootstrap.Phases

/-!
# Signed phase families

Definition `st:improve2:phases`. The slab is a smooth temporal slab over `[0,T]` with a normal
product and an adapted frame. A member of a family has a birth time, a sign and at every angle a
phase on the closed strip from its birth to `T`. A phase which is smooth up to the caps of its strip
is recorded by a smooth extension to the slab. For a singleton strip this includes the germ which
gives its time derivative. All conditions are imposed on the strip only.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Angular (Sphere)
open Coarea (sliceGradient slope)
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M]

/-- The slab of `st:improve2:phases`, with the time orientation given by its unit normal. -/
structure PhaseSlab (g : BilinearField (𝓡∂ 4) M) (t : M → ℝ) {T : ℝ} (hT : 0 < T)
    [∀ s : Time.Domain.closedInterval hT, ChartedSpace X (Leaf (Time.Domain.closedInterval hT) t s)]
    where
  le_one : T ≤ 1
  space : Temporal.Space (𝓡∂ 4) g (Time.Domain.closedInterval hT) t
  clock : SmoothScalar (𝓡∂ 4) t
  flow : ℝ × Leaf (Time.Domain.closedInterval hT) t ⟨0,left_mem_Icc.mpr hT.le⟩ → M
  product : Temporal.ProductConclusion (𝓡∂ 4) g (Time.Domain.closedInterval hT) t
    ⟨0,left_mem_Icc.mpr hT.le⟩ (inclusion _ t _) flow
  frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p)
  orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0
  first : ∀ p, frame p 0 = normal (𝓡∂ 4) g t p
  smooth : ∀ i, SmoothField (𝓡∂ 4) fun p => frame p i

/-- A framed maximal slab of length at most one is a slab for phase families. -/
def Slab.phaseSlab (S : Slab.{u}) (hS : S.τ ≤ 1) : PhaseSlab S.g S.t S.positive where
  le_one := hS
  space := S.maximal.space
  clock := S.maximal.clock
  flow := S.maximal.product S.zero
  product := S.maximal.product_result S.zero
  frame := S.frame
  orthonormal := S.orthonormal
  first := S.first
  smooth := S.smooth

variable {Γ : Type v} [MeasurableSpace Γ]

/-- The birth domain `{t(x) ≥ s_γ}` in the triples `(γ,ω,x)`. -/
def birthDomain (birth : Γ → ℝ) (t : M → ℝ) : Set ((Γ × Sphere) × M) :=
  {z | birth z.1.1 ≤ t z.2}

variable [MeasurableSpace M]

omit [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
theorem birthDomain_measurable [BorelSpace M] {birth : Γ → ℝ} {t : M → ℝ} (hb : Measurable birth)
    (ht : Continuous t) : MeasurableSet (birthDomain birth t) :=
  measurableSet_le (hb.comp (measurable_fst.comp measurable_fst))
    (ht.measurable.comp measurable_snd)

variable {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ} {T : ℝ} {hT : 0 < T}
    [∀ s : Time.Domain.closedInterval hT, ChartedSpace X (Leaf (Time.Domain.closedInterval hT) t s)]

/-- A signed phase family over the measure space `(Γ,ν)`. -/
structure SignedFamily (D : PhaseSlab g t hT) (ν : Measure Γ) where
  sigmaFinite : SigmaFinite ν
  birth : Γ → ℝ
  birth_mem : ∀ γ, birth γ ∈ Icc 0 T
  sign : Γ → Sign
  measurable_birth : Measurable birth
  measurable_sign : Measurable sign
  u : Γ → Sphere → M → ℝ
  smooth : ∀ γ θ, SmoothScalar (𝓡∂ 4) (u γ θ)
  measurable_u : Measurable fun z : birthDomain birth t => u z.val.1.1 z.val.1.2 z.val.2
  measurable_derivative : ∀ α, Measurable fun z : birthDomain birth t =>
    mvfderiv (𝓡∂ 4) (u z.val.1.1 z.val.1.2) z.val.2 (D.frame z.val.2 α)
  positive : ∀ γ θ p, birth γ ≤ t p → 0 < slope (𝓡∂ 4) g t (u γ θ) p
  signed : ∀ γ θ p, birth γ ≤ t p → mvfderiv (𝓡∂ 4) (u γ θ) p (normal (𝓡∂ 4) g t p) =
    -(sign γ).val * slope (𝓡∂ 4) g t (u γ θ) p

namespace SignedFamily

variable {D : PhaseSlab g t hT} {ν : Measure Γ} (F : SignedFamily D ν) (γ : Γ) (θ : Sphere)

/-- The strip `{s_γ ≤ t ≤ T}`. -/
def strip : Set M := {p | F.birth γ ≤ t p}

/-- The null lapse `b = |∇u|⁻¹`. -/
def b (p : M) : ℝ := (slope (𝓡∂ 4) g t (F.u γ θ) p)⁻¹

/-- The unit normal `N = b ∇u` of the sections. -/
def N (p : M) : TangentSpace (𝓡∂ 4) p := F.b γ θ p • sliceGradient (𝓡∂ 4) g t (F.u γ θ) p

/-- The null vector `ℓ = T + σ N`. -/
def ell (p : M) : TangentSpace (𝓡∂ 4) p :=
  normal (𝓡∂ 4) g t p + (F.sign γ).val • F.N γ θ p

/-- The conjugate null vector `T - σ N`. -/
def ellBar (p : M) : TangentSpace (𝓡∂ 4) p :=
  normal (𝓡∂ 4) g t p - (F.sign γ).val • F.N γ θ p

/-- The projection of the slice gradient of a scalar onto `N^⊥`. -/
def angular (f : M → ℝ) (p : M) : TangentSpace (𝓡∂ 4) p :=
  sliceGradient (𝓡∂ 4) g t f p - g p (sliceGradient (𝓡∂ 4) g t f p) (F.N γ θ p) • F.N γ θ p

/-- The length of the gradient of a scalar along the sections. -/
def angularLength (f : M → ℝ) (p : M) : ℝ := √(g p (F.angular γ θ f p) (F.angular γ θ f p))

/-- The level `H_{γ,ω,v}` in the strip. -/
def level (v : ℝ) : Set M := {p | F.birth γ ≤ t p ∧ F.u γ θ p = v}

variable {γ θ} {p : M}

omit [IsManifold (𝓡∂ 4) ∞ M]

theorem b_pos (hp : F.birth γ ≤ t p) : 0 < F.b γ θ p := inv_pos.mpr (F.positive γ θ p hp)

theorem sign_sq : (F.sign γ).val * (F.sign γ).val = 1 := by
  rcases (F.sign γ).property with h | h <;> rw [h] <;> norm_num

theorem N_unit (hp : F.birth γ ≤ t p) : g p (F.N γ θ p) (F.N γ θ p) = 1 := by
  have h₀ := F.positive γ θ p hp
  have h : g p (sliceGradient (𝓡∂ 4) g t (F.u γ θ) p) (sliceGradient (𝓡∂ 4) g t (F.u γ θ) p) =
      slope (𝓡∂ 4) g t (F.u γ θ) p ^ 2 :=
    (Real.sq_sqrt (Real.sqrt_pos.mp h₀).le).symm
  rw [N,map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,h,b]
  field_simp

/-- `e₀u = -σ b⁻¹` for the frame. -/
theorem derivative_zero (hp : F.birth γ ≤ t p) :
    mvfderiv (𝓡∂ 4) (F.u γ θ) p (D.frame p 0) = -(F.sign γ).val * (F.b γ θ p)⁻¹ := by
  rw [D.first,F.signed γ θ p hp,b,inv_inv]

variable [IsManifold (𝓡∂ 4) ∞ M]

theorem N_tangent : mvfderiv (𝓡∂ 4) t p (F.N γ θ p) = 0 := by
  rw [N,map_smul,Dispersive.sliceGradient_tangent D.space.slab,smul_zero]

theorem normal_N : g p (normal (𝓡∂ 4) g t p) (F.N γ θ p) = 0 :=
  (Dispersive.time_perp_iff D.space.slab p _).mpr F.N_tangent

/-- The slice differential is `b⁻¹ N♭`. -/
theorem differential_tangent (hp : F.birth γ ≤ t p) {w : TangentSpace (𝓡∂ 4) p}
    (hw : mvfderiv (𝓡∂ 4) t p w = 0) :
    mvfderiv (𝓡∂ 4) (F.u γ θ) p w = (F.b γ θ p)⁻¹ * g p (F.N γ θ p) w := by
  rw [N,map_smul,smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (F.b_pos hp).ne',
    Dispersive.sliceGradient_pair D.space.slab _ hw]

omit F [MeasurableSpace M] in
theorem frame_tangent (j : Fin 3) : mvfderiv (𝓡∂ 4) t p (D.frame p j.succ) = 0 := by
  refine (Dispersive.time_perp_iff D.space.slab p _).mp ?_
  rw [← D.first]
  exact (D.orthonormal p 0 j.succ).trans (if_neg (Fin.succ_ne_zero j).symm)

/-- `e_j u = b⁻¹ g(N,e_j)` for the spatial frame. -/
theorem derivative_succ (hp : F.birth γ ≤ t p) (j : Fin 3) :
    mvfderiv (𝓡∂ 4) (F.u γ θ) p (D.frame p j.succ) =
      (F.b γ θ p)⁻¹ * g p (F.N γ θ p) (D.frame p j.succ) :=
  F.differential_tangent hp (frame_tangent j)

/-- `g(ℓ,·) = σ b du`. -/
theorem ell_dual (hp : F.birth γ ≤ t p) (w : TangentSpace (𝓡∂ 4) p) :
    g p (F.ell γ θ p) w = (F.sign γ).val * F.b γ θ p * mvfderiv (𝓡∂ 4) (F.u γ θ) p w := by
  have hb := (F.b_pos (θ := θ) hp).ne'
  have hN : sliceGradient (𝓡∂ 4) g t (F.u γ θ) p = (F.b γ θ p)⁻¹ • F.N γ θ p := by
    rw [N,inv_smul_smul₀ hb]
  rw [← D.space.slab.metric.toSmoothMetric.gradient_pairing,Dispersive.gradient_split,
    F.signed γ θ p hp,hN,ell]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  have hs := F.sign_sq (γ := γ)
  have he : slope (𝓡∂ 4) g t (F.u γ θ) p = (F.b γ θ p)⁻¹ := (inv_inv _).symm
  rw [he]
  field_simp
  linear_combination -g p (normal (𝓡∂ 4) g t p) w * hs

theorem ell_label (hp : F.birth γ ≤ t p) : mvfderiv (𝓡∂ 4) (F.u γ θ) p (F.ell γ θ p) = 0 := by
  rw [ell,map_add,map_smul,F.signed γ θ p hp,F.differential_tangent hp F.N_tangent,F.N_unit hp,b,
    inv_inv,smul_eq_mul]
  ring

theorem ell_null (hp : F.birth γ ≤ t p) : g p (F.ell γ θ p) (F.ell γ θ p) = 0 := by
  rw [F.ell_dual hp,F.ell_label hp,mul_zero]

theorem ell_normal : g p (normal (𝓡∂ 4) g t p) (F.ell γ θ p) = -1 := by
  rw [ell,map_add,map_smul,F.normal_N,smul_zero,add_zero]
  exact D.space.slab.unit p

end SignedFamily
end Curvature.Strategy
