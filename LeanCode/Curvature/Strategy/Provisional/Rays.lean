import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.Buffer.Rays
import Curvature.Strategy.Provisional.Normal

/-!
# Rays on the signed faces of a prefix

For Definition `st:fd152-2:broad`. With `1/2 ≤ n ≤ 1` and `Λ⁻¹I ≤ g ≤ ΛI` each phase `-v_σ` makes
the product a uniform slab with an increasing phase. The spatial part `nN` of the generator `nL` is
smooth up to the caps with Euclidean speed at most `√Λ`, so its flow from time zero exists over the
whole interval. The signed phase and its angular differential are constant along the flow. Hence
the rays of a face are exactly the flow lines through its initial section, and they stay in the
face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.PrefixFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {Y Y' : ℝ × E → E}
    {F G : ℝ × E → E}

/-- A flow depends on the values of the field over the time interval alone. -/
theorem congr (hF : PrefixFlow I Y F G) (h : ∀ t ∈ I, ∀ x, Y' (t,x) = Y (t,x)) :
    PrefixFlow I Y' F G where
  smooth := hF.smooth
  inverse_smooth := hF.inverse_smooth
  solution x t ht := (hF.solution x t ht).congr_deriv (h t ht _).symm
  initial := hF.initial
  left := hF.left
  right := hF.right
  unique x w h₀ hw := hF.unique x w h₀ fun t ht => (hw t ht).congr_deriv (h t ht _)

end Curvature.Optical.PrefixFlow

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign Ψ)

variable {S Λ : ℝ}

/-- Uniform bounds of a transported datum in the normal coordinates, `1/2 ≤ n ≤ 1` and
`Λ⁻¹I ≤ g ≤ ΛI`. -/
structure UniformDatum (T : TransportedDatum S) (Λ : ℝ) : Prop where
  one : 1 ≤ Λ
  lapse : ∀ t ∈ Icc 0 S, ∀ x : Space, T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1
  comparison : ∀ t ∈ Icc 0 S, ∀ x v : Space,
    Λ⁻¹ * ‖v‖^2 ≤ T.slab.slice (t,x) v v ∧ T.slab.slice (t,x) v v ≤ Λ * ‖v‖^2

/-- The spatial part `nN` of the generator `nL = ∂_t + nN` of the signed phase, `N = b∇v_σ`. -/
def rayVelocity (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (p : Event) : Space :=
  T.slab.n p • T.V σ p θ

/-- A ray of the face `{v_σ = c}`. It is a trajectory of `nL` over the entire interval `[0,S]` and
starts at time zero on the face. -/
structure IsRay (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c : ℝ) (γ : ℝ → Space) :
    Prop where
  initial : T.v σ (0,γ 0) θ = c
  velocity : ∀ t ∈ Icc 0 S, HasDerivWithinAt γ (rayVelocity T σ θ (t,γ t)) (Icc 0 S) t

section Generator
variable (T : TransportedDatum S) {σ : Sign} {θ : Sphere} {c : ℝ} {γ : ℝ → Space}

include T in
theorem zero_time : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr T.pos.le

variable {T}

/-- `(1,nN) = nL`. -/
theorem generator_velocity {p : Event} (hp : p.1 ∈ Icc 0 S) :
    ((1:ℝ),rayVelocity T σ θ p) = T.slab.n p • (T.phase σ).L p θ := by
  have hL : (T.phase σ).L p θ = ((T.slab.n p)⁻¹,T.V σ p θ) := by
    change T.slab.T p + (T.phase σ).N p θ = _
    rw [T.phase_N hp]
    exact Prod.ext (add_zero _) (zero_add _)
  rw [hL,Prod.smul_mk,smul_eq_mul,mul_inv_cancel₀ (T.slab.positive p.1 hp p.2).ne']
  rfl

/-- The lift of a ray to the slab is a trajectory of `nL`. -/
theorem IsRay.generator (h : IsRay T σ θ c γ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => (s,γ s))
      (T.slab.n (t,γ t) • (T.phase σ).L (t,γ t) θ) (Icc 0 S) t := by
  rw [← generator_velocity (T := T) (σ := σ) (θ := θ) (p := (t,γ t)) ht]
  exact (hasDerivWithinAt_id t _).prodMk (h.velocity t ht)

end Generator

namespace UniformDatum

variable {T : TransportedDatum S} (h : UniformDatum T Λ) (σ : Sign) (θ : Sphere)

/-- The datum with the increasing phase `-v_σ` as a uniform optical slab. -/
def buffer : Buffer.BufferSlab S Λ where
  pos := T.pos
  slab := T.slab
  phase := T.phase σ
  S_le := T.le_one
  one_le_Λ := h.one
  vacuum := T.vacuum
  maximal := T.maximal
  lapse := h.lapse
  lower t ht x v := (h.comparison t ht x v).1
  upper t ht x v := (h.comparison t ht x v).2

/-- The signed phase as a normalized phase of the product. -/
theorem buffer_neg : (h.buffer σ).neg = fun q => T.v σ (q.1,q.2.1) q.2.2 :=
  funext fun _ => neg_neg _

include h

theorem buffer_velocity {p : Event} (hp : p.1 ∈ Icc 0 S) :
    (h.buffer σ).velocity θ p = rayVelocity T σ θ p :=
  congrArg (T.slab.n p • ·) (congrArg Prod.snd (T.phase_N (σ := σ) (θ := θ) hp))

theorem product_velocity {p : Event} (hp : p.1 ∈ Icc 0 S) :
    (h.buffer σ).product.velocity (h.buffer σ).neg θ p = rayVelocity T σ θ p :=
  ((h.buffer σ).velocity_neg θ hp).trans (h.buffer_velocity σ θ hp)

/-- The Euclidean speed of the rays is at most `√Λ`. -/
theorem velocity_le {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) : ‖rayVelocity T σ θ (t,x)‖ ≤ √Λ := by
  rw [← h.buffer_velocity σ θ (p := (t,x)) ht]
  exact (h.buffer σ).velocity_le ht θ x

theorem velocity_smooth : Slab.Smooth (Icc 0 S) (rayVelocity T σ θ) := fun p hp =>
  ((h.buffer σ).neg_phase.smooth_velocity θ p hp).congr (by
    filter_upwards [self_mem_nhdsWithin] with q hq using h.product_velocity σ θ hq.1)

/-- The bounded flow of `nN` from time zero over the entire interval. -/
theorem exists_flow : ∃ F G : Event → Space, PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G :=
  prefix_flow T.pos (.inl rfl) (h.velocity_smooth σ θ) (Real.sqrt_nonneg Λ)
    fun _ ht x => h.velocity_le σ θ ht x

variable {σ θ} {F G : Event → Space} (hF : PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G)
include hF

theorem product_flow : PrefixFlow (Icc 0 S)
    ((h.buffer σ).product.velocity (h.buffer σ).neg θ) F G :=
  hF.congr fun _ ht _ => h.product_velocity σ θ ht

/-- The signed phase and its angular differential at fixed x are constant along the flow. -/
theorem labels_constant {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ (F (t,x)) =
      Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) 0 θ x := by
  rw [← h.buffer_neg σ]
  exact NormalizedPhase.labels_constant (h.buffer σ).neg_phase (h.product_flow hF) ht x

theorem phase_constant {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    T.v σ (t,F (t,x)) θ = T.v σ (0,x) θ :=
  congrArg (fun q => (WithLp.ofLp q).1) (h.labels_constant hF ht x)

omit h in
/-- The flow lines through the initial section are the rays of the face. -/
theorem flow_ray {c : ℝ} {x : Space} (hx : T.v σ (0,x) θ = c) :
    IsRay T σ θ c fun t => F (t,x) where
  initial := by rwa [hF.initial]
  velocity := hF.solution x

omit h in
theorem ray_flow {c : ℝ} {γ : ℝ → Space} (hγ : IsRay T σ θ c γ) :
    EqOn γ (fun t => F (t,γ 0)) (Icc 0 S) := hF.unique (γ 0) γ rfl hγ.velocity

omit hF in
/-- A ray stays in its face. -/
theorem ray_mem {c : ℝ} {γ : ℝ → Space} (hγ : IsRay T σ θ c γ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    T.v σ (t,γ t) θ = c := by
  obtain ⟨F,G,hF⟩ := h.exists_flow σ θ
  have he : γ t = F (t,γ 0) := ray_flow hF hγ ht
  rw [he,h.phase_constant hF ht]
  exact hγ.initial

omit hF in
/-- Through every point of the face at any time passes one ray, up to its values on `[0,S]`. -/
theorem exists_ray {c t : ℝ} (ht : t ∈ Icc 0 S) {x : Space} (hx : T.v σ (t,x) θ = c) :
    ∃ γ, IsRay T σ θ c γ ∧ γ t = x ∧ ∀ γ', IsRay T σ θ c γ' → γ' t = x → EqOn γ' γ (Icc 0 S) := by
  obtain ⟨F,G,hF⟩ := h.exists_flow σ θ
  have h₀ : T.v σ (0,G (t,x)) θ = c := by
    rw [← h.phase_constant hF ht,hF.right t ht]
    exact hx
  refine ⟨fun s => F (s,G (t,x)),flow_ray hF h₀,hF.right t ht x,fun γ' hγ he => ?_⟩
  have hr := ray_flow hF hγ
  have hz : γ' 0 = G (t,x) := by
    rw [← he,hr ht]
    exact (hF.left t ht _).symm
  intro s hs
  rw [hr hs,hz]

end UniformDatum

/-! ### Prefix inputs -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The transported phases of prefix inputs with a metric comparison have uniform bounds. -/
theorem Inputs.uniformDatum (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) :
    UniformDatum I.transported Λ where
  one := hc.one_le
  lapse _ ht x := I.lapse_mem (y := (_,x)) ⟨ht,mem_univ x⟩
  comparison t ht x v := hc (t,x) ⟨ht,mem_univ x⟩ v

end Curvature.Strategy.Provisional
